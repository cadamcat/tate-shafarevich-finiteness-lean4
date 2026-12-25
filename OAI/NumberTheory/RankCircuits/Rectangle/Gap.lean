-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
public import OAI.NumberTheory.RankCircuits.Rectangle.Diff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

set_option synthInstance.maxSize 4096
namespace Params
variable (z : Params)

private theorem mdiv (s : Slot) :
    s.t ≤ (s.m z.n : ℝˢ) / z.n ∧ (s.m z.n : ℝˢ) / z.n ≤ s.t + 1/z.n := by
  have hn : 0 < (z.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast z.n
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                                  exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))
  rw [le_div_iff₀ hn, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', mul_comm s.t]
  exact ⟨(s.m_bounds z.n).1,(s.m_bounds z.n).2.le⟩

theorem sepBill_le (s : Slot) (p : HPrime) :
    (0 : ℝˢ) ≤ ((z.sepBill s p : ℤˢ) : ℝˢ) ∧
    z.fare p (z.sepBill s p) ≤
      2 * (s.t + 1/z.n) * (z.k.diff p + p.log) := by
  let d : ℕˢ := @Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) => @Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog (delta% (delta% ρ.1).2).K _
    (((fun hpb0 => (by
                    (set_option backward.isDefEq.respectTransparency false in
                     exact NF.diff._proof_1 (⟨⟨PUnit.unit, hpb0.fst.snd⟩, hpb0.snd⟩)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes), NumberField (StationField.K (delta% (delta% (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × StationField) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% ρ.1).2)) (delta% ρ.2)).1).2))) ρ) (delta% ρ.2)) (Real.log (Nat.cast (delta% ρ.2).val)))) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (fixed ℕ) (by
                    (set_option backward.isDefEq.respectTransparency false in
                     have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q6 q5 :);
                       have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q11 :)
                     exact Transfer.doneClose _ _ q13))
  have hd : (d : ℝˢ) ≤ z.k.diff p / p.log + 1 := by
    have h : 0 ≤ z.k.diff p / p.log := by (set_option backward.isDefEq.respectTransparency false in
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q6 : (Obj.El (fixed ℝ)) := 1 / 2
                                           have q7 := Tropic.Op.scaleMul _ _ _ q6 _ _ (Tropic.Op.divRow q4 (Tropic.Step.one q4) 2) (Tropic.Op.oneRow q4)
                                           have q8 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                           have q10 := fun (q2 : ¬Tropic.Good q4 true false q6) => Tropic.Op.scalePos q4 q6 1 0 (Tropic.Op.chain _ q6 _ 1 1 _ _ q7 q8) (Tropic.Step.sign_cover _ _ q2)
                                           have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) 2 q6 7 rfl rfl
                                           have q12 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q11 (Classical.byContradiction q10)
                                           have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) 0 (Tropic.Op.sub q4 q6
                                             (HPrime.log p)) 7 rfl rfl
                                           have q14 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q6 (HPrime.log p))) (Tropic.Op.leSub q4 q6 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                           have q15 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q13 q14
                                           have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15
                                           have q17 := Tropic.Lin.ofZero _ _ true (HPrime.log p) _ (@Tropic.Lin.radd q4 _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) q6 _ q11 (@Tropic.Op.subRow q4 q6 _))
                                           have q19 := Tropic.Op.divRow q4 (NF.diff z.k p) (HPrime.log p)
                                           have q20 := Tropic.Step.inv_good q4 (HPrime.log p) (Tropic.Op.inv q4 (HPrime.log p)) rfl true false
                                           have q24 := fun (q1 : ¬0 ≤ NF.diff z.k p / HPrime.log p) => have q22 := (fun (q18 : Tropic.Good q4 true false (HPrime.log p)) => have q21 := (Tropic.Step.prod_sign q4 (NF.diff z.k p)
                                             (Tropic.Op.inv q4 (HPrime.log p)) (NF.diff z.k p / HPrime.log p) q19 false false (NF.diff_nonneg z.k p) (Iff.mpr q20 q18) :); (q1 q21 :) :);
                                             (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) true (HPrime.log p) false
                                                (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                (Tropic.Lin.plus _ _ _ _ _ q17 _ q16) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q22 :)
                                           exact Classical.byContradiction q24)
    (suffices q0 : ∀ (capture : StationField), ∀ (x7 : Nat.Primes), (@LE.le ℝ _ 0 (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x7⟩) x7) (Real.log (Nat.cast x7.val)))) → @LE.le ℝ _ (@Nat.cast ℝ _
       (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x7⟩) x7) (Real.log (Nat.cast x7.val))))) (@HAdd.hAdd ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog capture.K _ (NF.diff._proof_1
       ⟨⟨PUnit.unit, capture⟩, x7⟩) x7) (Real.log (Nat.cast x7.val))) 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := fixed ℝ
        let q8 := NF.diff z.k p
        have q9 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q8 (HPrime.log p)
        have q14 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        let q21 := q8 / HPrime.log p
        have q38 := fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → StationField) (q28 : Rep q26 z.k q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q27
          (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → Nat.Primes) (q30 : Rep q26 p q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q29 q31 q30 :);
          have q33 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) _ (fixed ℕ) _ q32 (@Transfer.tr_std q26 Type ℕ) :); (Transfer.doneBase q26 _ q33 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Nat.Primes) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) StationField) q36 :)
        have q62 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q60 := (fun
          (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q58 := (fun
          (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q10 q5 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.diff._proof_2 z.k p) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => diffLog (q2 i).K (q4 i)) (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (HPrime.nat p) _ (fun i => (q4 i).val) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.num p) _ (fun i => Nat.cast (q4 i).val) (@Transfer.Prog.models_empty q1)
          (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q17) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.log p) _ (fun i => Real.log
          (Nat.cast (q4 i).val)) q13 q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q21 _ (fun i => diffLog (q2 i).K (q4 i) / Real.log (Nat.cast (q4 i).val)) q7 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q20) :);
          have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q57 := (fun (q24 : Reidx q1) (q25 : ∀ (i : ShelfModel.Sample), 0 ≤ diffLog (q2 (q24.run i)).K (q4 (q24.run i)) / Real.log (Nat.cast (q4
          (q24.run i)).val)) => have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx q1 _ _ _ q2 q3 q24)) (@Rep.reidx q1 _ _ p q4 q5 q24)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ (fun i => ⌈diffLog (q2 (q24.run i)).K (q4
          (q24.run i)) / Real.log (Nat.cast (q4 (q24.run i)).val)⌉₊) (@Transfer.Prog.models_empty q24.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast d) _ q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast d) _ (fun i => Nat.cast ⌈diffLog (q2 (q24.run i)).K (q4 (q24.run i)) / Real.log (Nat.cast (q4 (q24.run i)).val)⌉₊)
          (@Transfer.Prog.models_empty q24.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 z.k p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx q1 _ _ _ q2 q3 q24)) (@Rep.reidx q1 _ _ p q4 q5 q24)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => diffLog (q2 (q24.run i)).K (q4 (q24.run i)))
          (@Transfer.Prog.models_empty q24.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q4 (q24.run i)).val) (@Transfer.Prog.models_empty q24.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx q1 _ _ p q4 q5 q24))) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.num p) _ (fun i => Nat.cast (q4 (q24.run i)).val) (@Transfer.Prog.models_empty q24.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q45) :);
          have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q4 (q24.run i)).val)) q44 q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q21 _ (fun i => diffLog (q2 (q24.run i)).K (q4 (q24.run i)) / Real.log (Nat.cast (q4 (q24.run i)).val)) (@Transfer.Prog.models_empty q24.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q48) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ (fun i => 1) q49 (@Transfer.tr_std q24.stage ℝ 1) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q21 1) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q21 + 1) _ (fun i => diffLog (q2 (q24.run i)).K (q4 (q24.run i)) / Real.log (Nat.cast (q4
          (q24.run i)).val) + 1) q42 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 _ _ (q25 q54) :); (Transfer.doneBase q24.stage _
          (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeProof _ _ _ h _ q23 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q58 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q60 :)
        exact Transfer.doneClose _ _ q62); clear p d h; intro capture p h); exact (Nat.ceil_lt_add_one h).le
  have e : ((z.sepBill s p : ℤˢ) : ℝˢ) = 2 * (s.m z.n : ℝˢ) * d := by (suffices q0 : ∀ (x6 : Stamp), ∀ (capture : ℕ), ∀ (x8 : StationField), ∀ (x9 : Nat.Primes), @Eq ℝ (@Int.cast ℝ _ (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast
                                                                         (nat_lit 2) * Stamp.m x6 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x8.K _ (sepBill._proof_1 ⟨⟨PUnit.unit, x8⟩, x9⟩) x9) (Real.log
                                                                         (Nat.cast x9.val))))))) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 2) * Nat.cast (Stamp.m x6 capture)) (@Nat.cast ℝ _ (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _
                                                                         (@diffLog x8.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, x8⟩, x9⟩) x9) (Real.log (Nat.cast x9.val)))))) from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          let q10 : (Hy ℤ) := hnatCast (sepBill z s p)
                                                                          have q11 := @hnatCast._proof_1 ℤ instNatCastInt (sepBill z s p)
                                                                          let q12 := Slot.m s z.n
                                                                          have q13 := sepBill._proof_2 z p
                                                                          let q14 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊)
                                                                            (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                            (fixed StationField) Transfer.Prog.empty z.k) p) (fixed ℕ) q13
                                                                          have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q29 : (Hy ℝ) := hnatCast q12
                                                                          let q30 := 2 * q29
                                                                          have q31 := @instMulHy._proof_1 ℝ Real.instMul q30 (hnatCast d)
                                                                          have q50 := fun (q38 : ShelfModel.Stage) => have q48 := (fun (q39 : ShelfModel.Sample → StationField) (q40 : Rep q38 z.k q39) =>
                                                                            have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q39 (@Transfer.Prog.models_empty q38) q40 :); have q46 := (fun
                                                                            (q41 : ShelfModel.Sample → Nat.Primes) (q42 : Rep q38 p q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q41 q43 q42 :);
                                                                            have q45 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) _ (fixed ℕ) _ q44 (@Transfer.tr_std q38 Type ℕ) :);
                                                                            (Transfer.doneBase q38 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type Nat.Primes) q46 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) StationField) q48 :)
                                                                          have q67 := fun (q1 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
                                                                            (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i =>
                                                                            Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q65 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) =>
                                                                            have q63 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s z.n) _
                                                                            (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
                                                                            have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => Stamp.m (q2 i) (q4 i)) q15 q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                            (@instMulHy._proof_1 ℕ instMulNat 2 q12) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * q12) _ (fun i => Nat.cast 2 * Stamp.m
                                                                            (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q18 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => Stamp.m (q2 i) (q4 i))
                                                                            (@Transfer.Prog.models_empty q1) q16 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q12) _ q33 :);
                                                                            have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q29 _ (fun i => Nat.cast (Stamp.m (q2 i) (q4 i))) q32 q34 :);
                                                                            have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q29) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                            (fixed ℝ) _ q30 _ (fun i => Nat.cast 2 * Nat.cast (Stamp.m (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q36 :); have q61 := (fun
                                                                            (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 z.k q6) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q6
                                                                            (@Transfer.Prog.models_empty q1) q7 :); have q59 := (fun (q8 : ShelfModel.Sample → Nat.Primes) (q9 : Rep q1 p q8) => have q21 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Nat.Primes) hPrimes _ p _ q8 q20 q9 :); have q22 := (@Transfer.Prog.rep_read q1 ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ =>
                                                                            ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) (fixed ℕ) q13 (fun i => ⟨⟨PUnit.unit, q6 i⟩, q8 i⟩) q21 :);
                                                                            have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast (q8 i).val)⌉₊) q19 q22 :);
                                                                            have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (2 * q12) q14) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ (sepBill z s p) _ (fun i => Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast (q8 i).val)⌉₊)
                                                                            (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q10 _ (fun i => Nat.cast (Nat.cast 2 * Stamp.m (q2 i)
                                                                            (q4 i) * ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast (q8 i).val)⌉₊)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q25) :);
                                                                            have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q10) _ q26 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                            (Transfer.doneClose _ _ q50) _ q21 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ (fun i => ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast
                                                                            (q8 i).val)⌉₊) (@Transfer.Prog.models_empty q1) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast d) _ q52 :);
                                                                            have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast d) _ (fun i => Nat.cast ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast
                                                                            (q8 i).val)⌉₊) q37 q53 :); have q55 := (Transfer.tr_eq _ _ (hintCast q10) _ _ _ q27 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q54) :); have q57 := (fun
                                                                            (q56 : ShelfModel.Sample) => q0 (q2 q56) (q4 q56) (q6 q56) (q8 q56) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q55 q57) :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                            (Type 1) StationField) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q65 :)
                                                                          exact Transfer.doneClose _ _ q67); clear s p d hd; intro s capture capture p); simp
  constructor
  · (suffices q0 : ∀ (x7 : Stamp), ∀ (capture : ℕ), ∀ (x9 : StationField), ∀ (x10 : Nat.Primes), @LE.le ℝ _ 0 (@Int.cast ℝ _ (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x7 capture) (@Nat.ceil ℝ _ _ _
       (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x9.K _ (sepBill._proof_1 ⟨⟨PUnit.unit, x9⟩, x10⟩) x10) (Real.log (Nat.cast x10.val))))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 : (Hy ℤ) := hnatCast (sepBill z s p)
        have q12 := @hnatCast._proof_1 ℤ instNatCastInt (sepBill z s p)
        let q13 := Slot.m s z.n
        have q14 := sepBill._proof_2 z p
        let q15 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
          Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) (fixed ℕ) q14
        have q42 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q40 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q38 := (fun
          (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s z.n) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
          (@Transfer.Prog.models_empty q1) q3) q5) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => Stamp.m (q2 i) (q4 i)) q16 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat 2 q13) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * q13) _ (fun i => Nat.cast 2 * Stamp.m (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q19 :);
          have q36 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 z.k q6) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q6 (@Transfer.Prog.models_empty q1) q7 :);
          have q34 := (fun (q8 : ShelfModel.Sample → Nat.Primes) (q9 : Rep q1 p q8) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q8 q21 q9 :); have q23 := (@Transfer.Prog.rep_read q1
          ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
          (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) (fixed ℕ) q14 (fun i => ⟨⟨PUnit.unit, q6 i⟩, q8 i⟩) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q15 _ (fun i => ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast (q8 i).val)⌉₊) q20 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (2 * q13) q15) _ q24 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (sepBill z s p) _ (fun i => Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast (q8 i).val)⌉₊)
          (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q11 _ (fun i => Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast
          (q8 i).val)⌉₊)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q26) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q11) _ q27 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast q11) _ (fun i => Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q6 i).K (q8 i) / Real.log (Nat.cast (q8 i).val)⌉₊))) q10 q28 :);
          have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 (q2 q31) (q4 q31) (q6 q31) (q8 q31) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q30 q32) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q40 :)
        exact Transfer.doneClose _ _ q42); clear s p d hd e; intro s capture capture p); positivity
  calc
    _ = 2 * ((s.m z.n : ℝˢ) / z.n) * ((d:ℝˢ) * p.log) := by rw [fare,e]; ring
    _ ≤ _ := by
      have d0 : 0 ≤ (d:ℝˢ) := by (suffices q0 : ∀ (capture : StationField), ∀ (x8 : Nat.Primes), @LE.le ℝ _ 0 (@Nat.cast ℝ _ (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x8⟩) x8)
                                    (Real.log (Nat.cast x8.val))))) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q7 z.k q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ z.k _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun (q10 : ShelfModel.Sample → Nat.Primes) (q11 : Rep q7 p q10) => have q13 := (Transfer.Prog.models_push _
                                       (fun ρ => Nat.Primes) hPrimes _ p _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) _ (fixed ℕ) _ q13
                                       (@Transfer.tr_std q7 Type ℕ) :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Nat.Primes) q15 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) StationField) q17 :)
                                     have q34 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                       have q32 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Nat.Primes) hPrimes _ p _ q4 q20 q5 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _
                                       (fun i => ⌈diffLog (q2 i).K (q4 i) / Real.log (Nat.cast (q4 i).val)⌉₊) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@hnatCast._proof_1 ℝ Real.instNatCast d) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast d) _ (fun i => Nat.cast ⌈diffLog (q2 i).K (q4 i) / Real.log (Nat.cast
                                       (q4 i).val)⌉₊) q6 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 q27) (q4 q27) :); (Transfer.doneBase q1 _
                                       (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q30 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q32 :)
                                     exact Transfer.doneClose _ _ q34); clear p d hd e; intro capture p); positivity
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (mdiv z s).2 (by norm_num)
      · refine le_trans (mul_le_mul_of_nonneg_right hd p.log_pos.le) ?_
        rw [add_mul, one_mul, div_mul_cancel₀ _ p.log_pos.ne']
      · exact mul_nonneg d0 p.log_pos.le
      · (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 : (Hy ℝ) := hnatCast z.n
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         have q6 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 1 / q3) fun h => Tropic.Op.inv q5 q3) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => Slot.t s + 1 / q3) fun h =>
           2 * (Slot.t s + 1 / q3))) }) 0 (1 / q3) 19 rfl rfl
         have q7 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 1 / q3) fun h => Tropic.Op.inv q5 q3) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => Slot.t s + 1 / q3) fun h =>
           2 * (Slot.t s + 1 / q3))) }) 1 (Tropic.Op.inv q5 q3) 19 rfl rfl
         have q8 := Tropic.Op.scaleMul _ _ _ (1 / q3) _ _ (Tropic.Op.divRow q5 (Tropic.Step.one q5) q3) (Tropic.Op.oneRow q5)
         have q9 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q8) 2
         have q10 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 19 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) rfl)) 2
         have q11 := Tropic.Lin.rzPlus _ _ _ q10 _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ _ _ 1 2 rfl (@Tropic.Op.castRow q5 2)))
         have q12 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (Tropic.Lin.rzPlus _ _ _ q9 _ q11)
         have q15 := fun (q13 : ¬Tropic.Good q5 true false (Tropic.Op.inv q5 q3)) => @Iff.mp (q3 > 0) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _
           (@Tropic.Step.inv_good q5 q3 _ rfl _ _) (@Tropic.Step.sign_cover q5 _ q13))
         have q16 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q7 (Classical.byContradiction q15)
         have q17 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q16 2
         have q18 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 1 / q3) fun h => Tropic.Op.inv q5 q3) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => Slot.t s + 1 / q3) fun h =>
           2 * (Slot.t s + 1 / q3))) }) 4 (2 * (Slot.t s + 1 / q3)) 19 rfl rfl
         have q23 := fun (q1 : ¬0 ≤ 2 * (Slot.t s + 1 / q3)) => have q19 := (Tropic.Step.sign_cover q5 (2 * (Slot.t s + 1 / q3)) q1 :); have q20 := (Tropic.Lin.ofGood _ _ true (Slot.t s) true _ _ q18 q19 :);
           have q21 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q20 :);
           (Tropic.Lin.finish q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 1 / q3) fun h => Tropic.Op.inv q5 q3) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => Slot.t s + 1 / q3) fun h =>
              2 * (Slot.t s + 1 / q3))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
              (Tropic.Pack.spot (Nat.pow 19 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
              (Tropic.Pack.spot (Nat.pow 19 3)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q21) 1
              (@Tropic.checked q5 _ _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ _) (@Slot.t_pos s)) :)
         exact Classical.byContradiction q23)

theorem ratioBill_load (s : Slot) :
    s.t ≤ ((z.ratioBill s : ℤˢ) : ℝˢ) / z.n ∧
    ((z.ratioBill s : ℤˢ) : ℝˢ) / z.n ≤ s.t + 1/z.n := by
  rw [ratioBill, hintCast_hnatCast]
  exact mdiv z s

/-- Sufficient shift gap from any mode into any mode. -/
def toll (s : Slot) (p : HPrime) :=
  z.fare p (z.ratioBill s) + z.fare p (z.sepBill s p)

set_option maxHeartbeats 4000000 in
theorem toll_le {p} (hp : z.Has p) (s : Slot) :
    z.toll s p ≤ₐ[z.G.v] s.t * (2 * z.k.diff p + 3 * p.log) := by
  have b : z.toll s p ≤ s.t * (2 * z.k.diff p + 3 * p.log) +
      1/(z.n:ℝˢ) * (2 * z.k.diff p + 3 * p.log) := by
    rw [toll, fare_eq]
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (z.ratioBill_load s).2 p.log_pos.le)
      (z.sepBill_le s p).2) (le_of_eq (by ring))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.G
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := z.k
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q7 := HPrime.log p
   let q8 := 2 * NF.diff q5 p + 3 * q7
   let q9 := Slot.t s * q8
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   have q14 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.sharp) (hnatCast q2.T) q13) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q16 := fun (q10 : (Tropic.Good q12 false false (hnatCast q2.T ^ 4) :)) => have q15 := (@Iff.mp (Tropic.Good q12 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q12 false false (hnatCast q2.T))
     (@Tropic.Step.pow_zero_link q12 _ _ 3 rfl) q10 :); (Tropic.Step.cmp_z _ _ _ _ q14 q15 :)
   let q17 := Scale.v q2.u
   let q18 := Scale.v q2.h
   let q19 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Scale.v q2.sharp) q17) (Scale.v q2.r)) q18
   let q20 := toll z s p - q9
   let q21 := max q20 0
   let q22 : (Obj.El (fixed ℝ)) := 1 / hnatCast q2.n
   let q23 := Tropic.Op.sub q12 q21 (Tropic.Step.zero q12)
   let q24 := Tropic.Op.sub q12 (1 / 2) q7
   let q25 := Tropic.Op.inv q12 2
   let q26 := Tropic.Op.sub q12 (NF.diff q5 p) (NF.rd q5)
   let q27 : (Tropic.Basis q12) := { base := 43, env := Tropic.fork q12 18 (Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => Tropic.Step.cost q12 q3) fun h => q13) (Tropic.fork q12 2 (fun h => q3)
                                       fun h => hnatCast q2.T ^ 4)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => hnatCast q2.n) fun h => Tropic.Op.inv q12 (hnatCast q2.n)) (Tropic.fork q12 6 (fun h => q21) (Tropic.fork q12 7 (fun h =>
                                       q7) fun h => q22)))) (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q8) fun h => q22 * q8) (Tropic.fork q12 11 (fun h => hnatCast q2.T) (Tropic.fork q12 12 (fun h => q23) fun h =>
                                       q24))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h => q2.bar) fun h => q18) (Tropic.fork q12 16 (fun h => Tropic.Step.cost q12 q18) (Tropic.fork q12 17 (fun h => 1 / 2) fun h => q25)))))
                                       (Tropic.fork q12 27 (Tropic.fork q12 22 (Tropic.fork q12 20 (Tropic.fork q12 19 (fun h => q20) fun h => q9) (Tropic.fork q12 21 (fun h => fare z p (hnatCast (ratioBill z s)) + fare z p (hnatCast
     (sepBill z s p))) fun h => Tropic.Op.sub q12 q21 q20)) (Tropic.fork q12 24 (Tropic.fork q12 23 (fun h => Tropic.Step.zero q12) fun h => q9 + q22 * q8) (Tropic.fork q12 25 (fun h => Tropic.Op.sub q12 (fare z p (hnatCast
     (ratioBill z s)) + fare z p (hnatCast (sepBill z s p))) (q9 + q22 * q8)) (Tropic.fork q12 26 (fun h => 2 * NF.diff q5 p) fun h => NF.diff q5 p)))) (Tropic.fork q12 32 (Tropic.fork q12 29 (Tropic.fork q12 28 (fun h => 3 * q7) fun h =>
     q26) (Tropic.fork q12 30 (fun h => NF.rd q5) (Tropic.fork q12 31 (fun h => Tropic.Step.cost q12 q17) fun h => q17))) (Tropic.fork q12 34 (Tropic.fork q12 33 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => 2)
     (Tropic.fork q12 35 (fun h => Tropic.Op.sub q12 (Scale.v ⊥) 2) (Tropic.fork q12 36 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q12 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))))))) }
   have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl)
   have q29 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q28) 4
   have q30 := Tropic.spot_intro q12 q27 4 (hnatCast q2.n) 43 rfl rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.sharp) (hnatCast q2.n) (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q32 := Tropic.Mag.ofInv _ _ _ _ q30 _ _ (@Tropic.spot_intro q12 q27 5 _ 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q31)
   have q33 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q32)
   have q36 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q2.bar q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q37 := Tropic.Step.cmp_link q12 (Scale.v q2.r) q2.bar q13 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q36)
   have q38 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q28)
   let q40 := Tropic.Step.two q12
   have q41 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q28)
   have q42 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q43 := @Iff.mp _ (¬Tropic.Cmp q12 q18 q3 q13) (@Iff.refl _) (And.right (And.right q42))
   have q44 := Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.cost_lb q12 q3) (Tropic.Step.cmp_z _ _ _ _ q43)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q12 q40 q3 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q51 := Tropic.checked q12 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))))) 43 rfl rfl
   have q53 := fun (q39 : Tropic.Cmp q12 q40 (Tropic.Step.cost q12 q3) q13) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q27 0 _ 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) q39 q44
     (Tropic.Mag.rootMark q12 q40) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q27 0 _ 43 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q12 q27 _ 43 rfl rfl) :);
     have q47 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q27 0 _ 43 rfl rfl) q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.weak q12 q27 q40 q40 q3 _ (Tropic.spot_intro q12 q27 2 q3 43 rfl rfl) _ _
     (@Tropic.spot_intro q12 q27 0 _ 43 rfl rfl) (Tropic.Step.cost_lb q12 q3) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.rootMark q12 q40)) :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q28) _ q48 :);
     have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 2 q3 43 rfl rfl) q50 q37 _ q49 q51 :); (Tropic.Mag.finish _ _ q52 :)
   have q54 := Tropic.Mag.weak _ _ _ q40 _ _ (@Tropic.spot_intro q12 q27 0 _ 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 2 q3 43 rfl rfl) (Tropic.Step.cost_ub _ _ q53) q44 (Tropic.Mag.twoMark q12 q19)
   have q55 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q19 _ _ (@Tropic.Mag.leftMark q12 q19 _ q18 (@Tropic.Mag.rootMark q12 q19)))
   have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q27 2 q3 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q43) q55
   have q57 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q54 _ q56)
   have q58 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q27 0 _ 43 rfl rfl) _ q57 (@Tropic.checked q12 q27 _ 43 rfl rfl)
   have q62 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q12 q13 2) (Tropic.Op.oneRow q12)
   have q63 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q27 17 (1 / 2) 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) _ _ q62
   have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q27 13 q24 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 17 (1 / 2) 43 rfl rfl) (Tropic.Op.subRow q12 (1 / 2) q7)
   have q65 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q64)
   have q67 := @Iff.mp _ (Tropic.Good q12 true true q24) (Tropic.Op.leSub q12 (1 / 2) q7) (And.left (HPrime.log_bounds p))
   have q68 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q12 q27 13 q24 43 rfl rfl) q67
   have q70 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
   have q72 := fun (q61 : ¬Tropic.Promo q12 true q25 q7) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) q61 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 7))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q68 :); (Tropic.Lin.finish q12 q27 true q25 true (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 43 18)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 43 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 43 13))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q69) 0 (@Tropic.checked q12 q27 _ 43 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q70) :)
   have q73 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72)
   have q76 := fun (q74 : Tropic.Good q12 false false q25) => Tropic.Op.scalePos _ _ _ _ q70 (Tropic.Step.of_zero _ _ true q74)
   have q77 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q19 _ _ (@Tropic.Mag.leftMark q12 q19 _ q18 (@Tropic.Mag.rootMark q12 q19)))
   have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) (Tropic.Step.cmp_link _ q40 _ _ q73 q76) q77
   have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.radd q12 q27 q20 _ (@Tropic.spot_intro q12 q27 19 q20 43 rfl rfl) q9 _ (@Tropic.spot_intro q12 q27 20 q9 43 rfl rfl) _ _
     (@Tropic.spot_intro q12 q27 21 _ 43 rfl rfl) (@Tropic.Op.subRow q12 _ q9))) _ (@Tropic.Lin.radd q12 q27 _ _ (@Tropic.spot_intro q12 q27 22 _ 43 rfl rfl) q20 _ (@Tropic.spot_intro q12 q27 19 q20 43 rfl rfl) q21 _
     (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl) (@Tropic.Op.subRow q12 q21 q20))
   have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.radd q12 q27 q23 _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 23 _ 43 rfl rfl) q21 _
     (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl) (@Tropic.Op.subRow q12 q21 _))) _ (@Tropic.Lin.rzPlus q12 q27 _ (@Tropic.Lin.radd q12 q27 q9 _ (@Tropic.spot_intro q12 q27 20 q9 43 rfl rfl) _ _
     (@Tropic.spot_intro q12 q27 10 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 24 _ 43 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q27 _ _ (@Tropic.spot_intro q12 q27 25 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 24 _ 43 rfl rfl) _ _
     (@Tropic.spot_intro q12 q27 21 _ 43 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
   have q82 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q80 _ q81)
   have q83 := Tropic.spot_intro q12 q27 23 (Tropic.Step.zero q12) 43 rfl rfl
   have q84 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q12)
   have q85 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ q83 (Tropic.Step.of_zero _ _ false q84)
   have q86 := Tropic.Lin.plus _ _ _ _ _ q82 (Tropic.Pack.spot (Nat.pow 43 23)) q85
   have q88 := Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.radd q12 q27 q23 _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) _ _ q83 q21 _ (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl)
     (@Tropic.Op.subRow q12 q21 _)))
   have q89 := Tropic.Lin.ofGood _ _ false q21 false _ _ q83 rfl
   have q99 := Tropic.spot_intro q12 q27 25 (Tropic.Op.sub q12 (fare z p (hnatCast (ratioBill z s)) + fare z p (hnatCast (sepBill z s p))) (q9 + q22 * q8)) 43 rfl rfl
   have q100 := @Iff.mp (toll z s p ≤ q9 + q22 * q8) (Tropic.Good q12 true true (Tropic.Op.sub q12 (fare z p (hnatCast (ratioBill z s)) + fare z p (hnatCast (sepBill z s p))) (q9 + q22 * q8))) (@Tropic.Op.leSub q12 _ _) b
   have q116 := Tropic.Mag.ofUnit _ _ q19 _ (@Tropic.Mag.negUnit q12 q27 _ (@Tropic.Mag.ofPow q12 q27 _ _ (@Tropic.spot_intro q12 q27 11 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 3 _ 43 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q12 _ _ q13 q14)))
   have q120 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q12 q27 q22 _ (Tropic.spot_intro q12 q27 8 q22 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 5 _ 43 rfl rfl) 1 1 (@Tropic.Op.scaleMul q12 q13 _ q22 1 1 (@Tropic.Op.divRow q12 q13 _)
     (Tropic.Op.oneRow q12)))
   have q134 := Tropic.checked q12 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 1))) 43 rfl rfl
   have q139 := Tropic.Op.scaleMul q12 3 q7 (3 * q7) 1 3 rfl (Tropic.Op.castRow q12 3)
   have q140 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q27 28 (3 * q7) 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) _ _ q139
   have q141 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q140) _ (@Tropic.Lin.radd q12 q27 _ _ (@Tropic.spot_intro q12 q27 26 _ 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 28 (3 * q7) 43 rfl rfl) q8 _
     (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) rfl)
   have q142 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.rscale q12 q27 _ _ (@Tropic.spot_intro q12 q27 26 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 27 _ 43 rfl rfl) 1 2 (@Tropic.Op.scaleMul q12 _ _ _ 1 2 rfl
     (Tropic.Op.castRow q12 2)))) _ q141
   have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q27 _ (@Tropic.Lin.rzNeg q12 q27 _ q64) 3) _ (@Tropic.Lin.rzTimes q12 q27 _ (@Tropic.Lin.radd q12 q27 q26 _ (@Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) _ _
     (@Tropic.spot_intro q12 q27 30 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 27 _ 43 rfl rfl) (@Tropic.Op.subRow q12 _ _)) 2)
   have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q27 _ (@Tropic.Lin.rzNeg q12 q27 _ q63) 3) _ q143
   have q145 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q142 _ q144)
   have q147 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q27 31 _ 43 rfl rfl) q77
   have q148 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v ⊥) q17 q13) (@Iff.refl _) (@And.left _ _ (@Settings.gaps q2))
   have q149 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q12 q27 32 q17 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 31 _ 43 rfl rfl) (Tropic.Step.cost_lb q12 q17) (Tropic.Step.cmp_z _ _ _ _ q148) (Tropic.Mag.twoMark q12 q19)
   have q153 := Tropic.spot_intro q12 q27 33 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 43 rfl rfl
   have q155 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q27 34 2 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (Tropic.Op.castRow q12 2)
   have q156 := Tropic.Lin.rzPlus _ _ _ q155 _ (@Tropic.Lin.rzTimes q12 q27 _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.rscale q12 q27 q25 _ (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) q13 _
     (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) 2 1 q70)) 2)
   have q157 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.radd q12 q27 _ _ (@Tropic.spot_intro q12 q27 35 _ 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 34 2 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 36 _ 43 rfl rfl)
     (@Tropic.Op.subRow q12 _ _))) _ (@Tropic.Lin.radd q12 q27 _ _ (@Tropic.spot_intro q12 q27 37 _ 43 rfl rfl) _ _ q153 _ _ (@Tropic.spot_intro q12 q27 36 _ 43 rfl rfl) (@Tropic.Op.subRow q12 _ _))
   have q158 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q156 _ q157)
   have q159 := Tropic.spot_intro q12 q27 35 (Tropic.Op.sub q12 (Scale.v ⊥) 2) 43 rfl rfl
   have q160 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 _ _) Scale.v_bot)
   have q161 := Tropic.Lin.plus _ _ _ _ _ q158 (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q159 q160)
   have q162 := Tropic.spot_intro q12 q27 37 (Tropic.Op.sub q12 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 43 rfl rfl
   have q163 := Tropic.Op.eqSub q12 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
   have q164 := @Iff.mp _ (Tropic.Good q12 false false (Tropic.Op.sub q12 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q163 rfl
   have q165 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ q162 (Tropic.Step.of_zero _ _ true q164)
   have q168 := fun (q154 : ¬Tropic.Promo q12 true q25 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q153 q154) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37))) q165 :);
     (Tropic.Lin.finish q12 q27 true q25 true (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 43 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 18)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.spot (Nat.pow 43 34)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 37)) (Tropic.Pack.spot (Nat.pow 43 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36))))))
        (Tropic.Pack.spot (Nat.pow 43 35))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37))))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q166) 3
        (@Tropic.checked q12 q27 _ 43 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q70) :)
   have q169 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q168)
   have q170 := Tropic.Mag.weak _ _ _ q40 _ _ q153 _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q40 _ _ q169 q76) (Tropic.Mag.rootMark q12 q40)
   have q172 := @Iff.mp _ (¬Tropic.Cmp q12 q40 q17 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_u q2))
   have q173 := Tropic.checked q12 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))))))) 43 rfl rfl
   have q175 := fun (q152 : Tropic.Cmp q12 q40 q17 q25) => have q171 := (Tropic.Mag.plus _ _ _ _ q170 _ (@Tropic.Mag.plus q12 q27 q40 _ (@Tropic.Mag.weak q12 q27 q40 q40 q25 _ (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) _ _ q153 q169 q76
     (Tropic.Mag.rootMark q12 q40)) _ (@Tropic.Mag.weak q12 q27 q40 q40 q17 _ (Tropic.spot_intro q12 q27 32 q17 43 rfl rfl) q25 _ (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) q152 (Tropic.Step.cmp_z _ _ _ _ q148)
     (Tropic.Mag.rootMark q12 q40))) :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 32 q17 43 rfl rfl) q172 q37 _ q171 q173 :); (Tropic.Mag.finish _ _ q174 :)
   have q176 := Tropic.Mag.strong _ _ q19 _ _ _ (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 32 q17 43 rfl rfl) q175 q76
   have q177 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q27 q19 _ (@Tropic.Mag.strong q12 q27 q19 _ q13 _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 11 _ 43 rfl rfl) q14 q37) 4) _ q176
   have q185 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q27 14 q2.bar 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q36)
     (@Tropic.Mag.rightMark q12 q19 _ _ (@Tropic.Mag.leftMark q12 q19 _ q18 (@Tropic.Mag.rootMark q12 q19)))
   have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 14 q2.bar 43 rfl rfl) q36 q37 _ q185 (@Tropic.checked q12 q27 _ 43 rfl rfl)
   have q187 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q27 16 _ 43 rfl rfl) (@Tropic.Mag.rightMark q12 q19 _ q18 (@Tropic.Mag.rootMark q12 q19))
   have q188 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.r) q18 q13) (@Iff.refl _) (@And.left _ _ (And.right q42))
   have q189 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q12 q27 15 q18 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 16 _ 43 rfl rfl) (Tropic.Step.cost_lb q12 q18) (Tropic.Step.cmp_z _ _ _ _ q188) (Tropic.Mag.twoMark q12 q19)
   have q190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q28) _ (Tropic.Mag.plus _ _ _ _ q187 _ q189)
   have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 15 q18 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right q42))) q37 _ q190
     (@Tropic.checked q12 q27 _ 43 rfl rfl)
   have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q28) _ (@Tropic.Mag.plus q12 q27 q19 _ (@Tropic.Mag.marked q12 q27 q19 q3 _ (@Tropic.spot_intro q12 q27 0 _ 43 rfl rfl) q58) _ (@Tropic.Mag.weak q12 q27 q19 q40 q3 _
     (Tropic.spot_intro q12 q27 2 q3 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 0 _ 43 rfl rfl) (Tropic.Step.cost_lb q12 q3) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q12 q19)))
   have q194 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 2 q3 43 rfl rfl) q43 q37 _ q193 q51
   have q201 := Tropic.spot_intro q12 q27 30 (NF.rd q5) 43 rfl rfl
   have q213 := Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.times q12 q27 q19 _ (@Tropic.Mag.strong q12 q27 q19 _ q13 _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 11 _ 43 rfl rfl) q14 q37) 4)
   have q216 := Tropic.spot_intro q12 q27 27 (NF.diff q5 p) 43 rfl rfl
   have q217 := Tropic.Lin.ofGood _ _ true q26 false _ _ q216 (NF.diff_nonneg q5 p)
   have q222 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.radd q12 q27 q26 _ (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) _ _ q201 _ _ q216 (@Tropic.Op.subRow q12 _ _))) 2
   have q223 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.radd q12 q27 _ _ (@Tropic.spot_intro q12 q27 26 _ 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 28 (3 * q7) 43 rfl rfl) q8 _
     (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) rfl)) _ q222
   have q224 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q27 _ (@Tropic.Lin.rscale q12 q27 _ _ (@Tropic.spot_intro q12 q27 26 _ 43 rfl rfl) _ _ q216 1 2 (@Tropic.Op.scaleMul q12 _ _ _ 1 2 rfl
     (Tropic.Op.castRow q12 2))) _ q140) _ q223
   have q227 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q27 _ (@Tropic.Lin.rscale q12 q27 _ _ (@Tropic.spot_intro q12 q27 26 _ 43 rfl rfl) _ _ q216 1 2 (@Tropic.Op.scaleMul q12 _ _ _ 1 2 rfl (Tropic.Op.castRow q12 2)))) _
     (Tropic.Lin.rzNeg _ _ _ q140)
   have q228 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q27 _ _ (@Tropic.spot_intro q12 q27 26 _ 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 28 (3 * q7) 43 rfl rfl) q8 _ (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) rfl) _
     (@Tropic.Lin.rzTimes q12 q27 _ (@Tropic.Lin.radd q12 q27 q26 _ (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) _ _ q201 _ _ q216 (@Tropic.Op.subRow q12 _ _)) 2)
   have q229 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q227 _ q228)
   have q241 := @Iff.mp _ (Tropic.Good q12 true true q26) (Tropic.Op.leSub q12 (NF.diff q5 p) (NF.rd q5)) (diff_le z p)
   have q242 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) q241
   have q243 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29))) q242 2
   have q251 := Tropic.Lin.ofGood _ _ true q7 false _ _ q201 (NF.rd_nonneg q5)
   have q252 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 30)) q251 2
   have q256 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q72)
   have q283 := fun (q281 : ¬Tropic.Good q12 true false q25) => Tropic.Op.scalePos _ _ _ _ q70 (Tropic.Step.sign_cover _ _ q281)
   have q284 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) (Classical.byContradiction q283)
   have q296 := Tropic.spot_intro q12 q27 3 ((hnatCast q2.T ^ 4 : (Obj.El (fixed ℝ))) :) 43 rfl rfl
   have q297 := Tropic.checked q12 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 43 1)) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 11)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 3)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))))))) 43 rfl rfl
   have q301 := fun (q1 : ¬AlmostLE q3 (toll z s p) q9) => have q35 := (fun (q34 : ¬Tropic.Cmp q12 q3 q13 q21) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl) (Classical.byContradiction q35) q37 q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q33 _ q59) :);
     have q93 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q37 :); have q95 := (fun (q87 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 q21 q20)) => have q90 := (Tropic.Op.maxComp q12 q20
     (Tropic.Step.zero q12) q87 :); have q91 := (Tropic.Lin.ofGood _ _ false q21 false _ _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 23)) q89 (Tropic.Pack.spot
     (Nat.pow 43 12)) q91 :); (Tropic.Lin.finish q12 q27 false q21 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 12))))
     (Tropic.Lin.plus _ _ _ _ _ q88 _ q92) 0 (@Tropic.checked q12 q27 _ 43 rfl rfl) q93 :) :); have q96 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q95) :); have q97 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _
     (@Tropic.spot_intro q12 q27 22 _ 43 rfl rfl) q96 :); have q108 := (fun (q103 : Tropic.Good q12 true true q23) => have q104 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxY q12 q20 (Tropic.Step.zero q12)) q103 :);
     have q105 := (Tropic.Lin.ofGood _ _ false q21 false _ _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 23)) q89 (Tropic.Pack.spot (Nat.pow 43 12)) q105 :);
     (Tropic.Lin.finish q12 q27 false q21 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12))
     (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q106) 0
     (@Tropic.checked q12 q27 _ 43 rfl rfl) q93 :) :); have q110 := (fun (q79 : ¬Tropic.Promo q12 true q23 (q22 * q8)) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q12 q27 10 _ 43 rfl rfl) q79 :);
     have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q99 q100) :);
     have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) q97 _ q101 :); (Tropic.Lin.finish q12 q27 true q23 true (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20))
     (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 21))))))) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 25)))))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q102) 0 (@Tropic.checked q12 q27 _ 43 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110) :); have q114 := (fun
     (q112 : Tropic.Good q12 false false q23) => Tropic.Lin.finish q12 q27 false q21 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 12))))
     (@Tropic.Lin.plus q12 q27 _ q21 _ q88 _ (@Tropic.Lin.plus q12 q27 _ q21 _ q89 _ (@Tropic.Lin.ofGood q12 q27 _ q21 _ q23 _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) q112))) 0 (@Tropic.checked q12 q27 _ 43 rfl rfl) q93 :);
     have q115 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q27 8 q22 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 10 _ 43 rfl rfl) rfl (Tropic.Step.cmp_link _ q40 _ _ q111 q114) :);
     have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q115) _ q116 :); have q118 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q78 _ q117) :); have q125 := (fun (q123 : Tropic.Good q12 false false q22) =>
     Tropic.Step.cmp_link _ q40 _ _ q111 q114 (@Tropic.Step.prod_left q12 q22 q8 _ rfl q123) :); have q127 := (fun (q119 : ¬Tropic.Cmp q12 q40 q22 (Tropic.Op.inv q12 (hnatCast q2.n))) => have q121 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (@Tropic.spot_intro q12 q27 5 _ 43 rfl rfl) q119 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q22 _ q120) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) q121 :);
     (Tropic.Lin.finish q12 q27 false q22 true (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.spot_intro q12 q27 8 q22 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 8)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 5)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) q122 0 (@Tropic.checked q12 q27 _ 43 rfl rfl) q125 :) :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q27 8 q22 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 5 _ 43 rfl rfl) (Classical.byContradiction q127) q125 (Tropic.Mag.twoMark q12 q19) :); have q129 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q12 q27 q19 q40 q23 _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 10 _ 43 rfl rfl) q111 q114 (Tropic.Mag.twoMark q12 q19)) _ q128 :); have q130 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q12 q27 q19 _ (@Tropic.Mag.strong q12 q27 q19 _ q13 _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 11 _ 43 rfl rfl) q14 q37) 4) _ q129 :); have q136 := (fun
     (q131 : ¬Tropic.Cmp q12 q40 q21 q23) => have q132 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 23)) q89
     (Tropic.Pack.spot (Nat.pow 43 12)) q132 :); (Tropic.Lin.finish q12 q27 false q21 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 12))))
     (Tropic.Lin.plus _ _ _ _ _ q88 _ q133) 0 q134 q93 :) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q27 6 q21 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) (Classical.byContradiction q136) q93
     (Tropic.Mag.twoMark q12 q19) :); have q150 := (Tropic.Mag.plus _ _ _ _ q149 _ (Tropic.Mag.ofUnit _ _ q19 _ q115) :); have q151 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q27 q19 _ (@Tropic.Mag.times q12 q27 q19 _
     (Tropic.Mag.ofUnit _ _ q19 _ q28) 5) _ (Tropic.Mag.plus _ _ _ _ q33 _ q59)) _ (Tropic.Mag.plus _ _ _ _ q147 _ q150) :); have q180 := (fun (q178 : Tropic.Good q12 false false q8) => Tropic.Step.cmp_link _ q40 _ _ q111 q114
     (@Tropic.Step.prod_right q12 q22 q8 _ rfl q178) :); have q196 := (fun (q146 : Tropic.Cmp q12 q40 q8 q25) => have q181 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) _ _
     (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) q146 q180 (Tropic.Mag.twoMark q12 q19) :); have q182 := (Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.plus _ _ _ _ q137 _ q181) :); have q183 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q116 _ q177) _ q182 :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q27 3 _ 43 rfl rfl) _ _ q30 q31 q16 _ (Tropic.Mag.plus _ _ _ _ q151 _ q183)
     (@Tropic.checked q12 q27 _ 43 rfl rfl) :); have q192 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q184 q186) q191 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q192 q194) :) :);
     have q197 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q27 18 q25 43 rfl rfl) q196 :); have q198 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q197 3 :); have q209 := (fun
     (q202 : Tropic.Cmp q12 q40 q8 (NF.rd q5)) => have q203 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q27 q19 _ (@Tropic.Mag.strong q12 q27 q19 _ q13 _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _
     (@Tropic.spot_intro q12 q27 11 _ 43 rfl rfl) q14 q37) 4) _ (@Tropic.Mag.plus q12 q27 q19 _ (@Tropic.Mag.weak q12 q27 q19 q17 _ _ q201 q13 _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) (@mod_rd z)
     (@Tropic.Step.cmp_link q12 q40 q8 _ q202 q180) q77) _ (@Tropic.Mag.weak q12 q27 q19 q40 q23 _ (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 10 _ 43 rfl rfl) q111 q114 (Tropic.Mag.twoMark q12 q19))) :);
     have q204 := (Tropic.Mag.plus _ _ _ _ q203 _ (@Tropic.Mag.plus q12 q27 q19 _ q128 _ (@Tropic.Mag.plus q12 q27 q19 _ (@Tropic.Mag.weak q12 q27 q19 q40 q8 _ (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) _ _ q201 q202 q180
     (Tropic.Mag.twoMark q12 q19)) _ q137)) :); have q205 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q27 q19 _ (@Tropic.Mag.plus q12 q27 q19 _ q29 _ q33) _ (@Tropic.Mag.plus q12 q27 q19 _ q59 _ q117)) _ q204 :);
     have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q27 3 _ 43 rfl rfl) _ _ q30 q31 q16 _ q205 (@Tropic.checked q12 q27 _ 43 rfl rfl) :); have q207 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q206 q186) q191 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q207 q194) :) :); have q210 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q201 q209 :); have q211 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) q210 2 :); have q214 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q115) _ q213 :); have q231 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q27 q19 _
     (@Tropic.Mag.strong q12 q27 q19 _ q13 _ (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 11 _ 43 rfl rfl) q14 q37) 4) _ (@Tropic.Mag.weak q12 q27 q19 q40 q23 _
     (Tropic.spot_intro q12 q27 12 q23 43 rfl rfl) _ _ (@Tropic.spot_intro q12 q27 10 _ 43 rfl rfl) q111 q114 (Tropic.Mag.twoMark q12 q19)) :); have q237 := (fun (q230 : Tropic.Cmp q12 q40 q8 q7) => have q232 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q116 _ q231) _ (@Tropic.Mag.plus q12 q27 q19 _ q128 _ (@Tropic.Mag.plus q12 q27 q19 _ (@Tropic.Mag.weak q12 q27 q19 q40 q8 _ (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) q7 _
     (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) q230 q180 (Tropic.Mag.twoMark q12 q19)) _ q137)) :); have q233 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q27 q19 _ (@Tropic.Mag.plus q12 q27 q19 _ q29 _ q33) _
     (@Tropic.Mag.plus q12 q27 q19 _ q59 _ (@Tropic.Mag.plus q12 q27 q19 _ q78 _ (Tropic.Mag.ofUnit _ _ q19 _ q115)))) _ q232 :); have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q12 q27 3 _ 43 rfl rfl) _ _ q30 q31 q16 _ q233 (@Tropic.checked q12 q27 _ 43 rfl rfl) :); have q235 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q234 q186) q191 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q235 q194) :) :); have q238 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) q237 :); have q239 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 7))) q238 3 :); have q240 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q201 q209) 2 :); have q244 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q229 _ q239) _ (Tropic.Lin.plus _ _ _ _ _ q240 _ q243) :); have q246 := (fun (q226 : ¬Tropic.Good q12 true true q8) => Tropic.Lin.finish q12 q27 true q8 true (Tropic.Pack.spot (Nat.pow 43 9))
     (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 26)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 27)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 7)) 3)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) 3)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29))) 2))) q244 0 (@Tropic.checked q12 q27 _ 43 rfl rfl) q226 :); have q248 := (fun
     (q225 : Tropic.Promo q12 true q7 q8) => Tropic.Step.promo_sign _ _ _ _ q225 (Classical.byContradiction q246) :); have q249 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) q248 :);
     have q250 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q224) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) q249 :); have q258 := (fun (q221 : ¬Tropic.Cmp q12 q40 q7 q26) =>
     have q253 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) q221 :); have q254 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 29)) q253 2 :);
     have q255 := (Tropic.Lin.plus _ _ _ _ _ q250 _ (Tropic.Lin.plus _ _ _ _ _ q252 _ q254) :); (Tropic.Lin.finish q12 q27 true q7 true (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 27)) 2))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 7)) 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 26)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot
     (Nat.pow 43 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 30)) 2) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 43 29)) 2))) q255 2 (@Tropic.checked q12 q27 _ 43 rfl rfl) q256 :) :); have q260 := (fun (q220 : Tropic.Good q12 true false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q258)
     (Tropic.Step.cmp_link _ q40 _ _ q73 q76) (Tropic.Step.sign_zero _ _ q220 q241) :); have q262 := (fun (q215 : ¬Tropic.Cmp q12 q40 q26 (NF.rd q5)) => have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 27)) q217
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q201 q215) :); have q219 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q27 _ q26 _ (@Tropic.Lin.radd q12 q27 q26 _
     (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) _ _ q201 _ _ (@Tropic.spot_intro q12 q27 27 _ 43 rfl rfl) (@Tropic.Op.subRow q12 _ _))) _ q218 :); (Tropic.Lin.finish q12 q27 true q26 false (Tropic.Pack.spot (Nat.pow 43 29))
     (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))))) q219 0 (@Tropic.checked q12 q27 _ 43 rfl rfl) q260 :) :); have q263 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q258) (Tropic.Step.cmp_link _ q40 _ _ q73 q76) :); have q264 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q262) q263 :); have q265 := (Tropic.Mag.weak _ _ _ _ _ _ q201 _ _
     (Tropic.spot_intro q12 q27 1 q13 43 rfl rfl) (mod_rd z) q264 q77 :); have q271 := (fun (q212 : Tropic.Cmp q12 q40 q8 q26) => have q266 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q265 _ q129) _
     (@Tropic.Mag.plus q12 q27 q19 _ q137 _ (@Tropic.Mag.plus q12 q27 q19 _ (@Tropic.Mag.weak q12 q27 q19 q40 q8 _ (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) q26 _ (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) q212 q180
     (Tropic.Mag.twoMark q12 q19)) _ (@Tropic.Mag.weak q12 q27 q19 q40 q26 _ (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) _ _ q201 (Classical.byContradiction q262) q263 (Tropic.Mag.twoMark q12 q19)))) :);
     have q267 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q60 _ q214) _ q266 :); have q268 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q27 3 _ 43 rfl rfl) _ _ q30 q31 q16 _ q267
     (@Tropic.checked q12 q27 _ 43 rfl rfl) :); have q269 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q268 q186) q191 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q269 q194) :) :);
     have q272 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q27 29 q26 43 rfl rfl) q271 :); have q273 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29))) q272 2 :); have q277 := (fun
     (q138 : ¬Tropic.Cmp q12 q40 q8 q24) => have q199 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q27 13 q24 43 rfl rfl) q138 :); have q200 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 13)) q199 3 :);
     have q274 := (Tropic.Lin.plus _ _ _ _ _ q200 _ (Tropic.Lin.plus _ _ _ _ _ q211 _ q273) :); have q275 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q145 _ q198) _ q274 :); (Tropic.Lin.finish q12 q27 false q8 true
     (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 43 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 27)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 28)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 7)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 18)) 1)))) 3) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))) 3) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 18))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 13)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) 2) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 29))) 2)))) q275 0 (@Tropic.checked q12 q27 _ 43 rfl rfl) q180 :) :); have q278 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q27 9 q8 43 rfl rfl) _ _ (Tropic.spot_intro q12 q27 13 q24 43 rfl rfl)
     (Classical.byContradiction q277) q180 (Tropic.Mag.twoMark q12 q19) :); have q289 := (fun (q287 : Tropic.Good q12 true false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q277) q180
     (Tropic.Step.sign_zero _ _ q287 q67) :); have q291 := (fun (q279 : ¬Tropic.Cmp q12 q40 q24 q7) => have q280 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) q279 :);
     have q285 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) q280 (Tropic.Pack.spot (Nat.pow 43 18)) q284 :); have q286 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q27 _ q24 _
     (Tropic.Lin.rzPlus _ _ _ q63 _ q64)) _ q285 :); (Tropic.Lin.finish q12 q27 true q24 false (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.spot_intro q12 q27 13 q24 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 18)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot
     (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.spot (Nat.pow 43 18)))) q286 0
     (@Tropic.checked q12 q27 _ 43 rfl rfl) q289 :) :); have q292 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q277) q180 :); have q293 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q27 13 q24 43 rfl rfl) _ _
     (Tropic.spot_intro q12 q27 7 q7 43 rfl rfl) (Classical.byContradiction q291) q292 (Tropic.Mag.twoMark q12 q19) :); have q294 := (Tropic.Mag.plus _ _ _ _ q137 _ (Tropic.Mag.plus _ _ _ _ q278 _ q293) :);
     have q295 := (Tropic.Mag.plus _ _ _ _ q118 _ (Tropic.Mag.plus _ _ _ _ q130 _ q294) :); have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _ q296 _ _ q30 q31 q16 _ q295 q297 :); have q299 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q298 q186) q191 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q299 q194) :)
   exact Classical.byContradiction q301)

/-- Number of turns for a mode gap. -/
def gapBill (s : Slot) (p : HPrime) (m n : Mode) :=
  z.step p (z.toll s p + z.fare p n.shift - z.fare p m.shift)

theorem gapBill_fare (s : Slot) (p : HPrime) (m n : Mode) :
    (0 : ℝˢ) ≤ ((z.gapBill s p m n : ℤˢ) : ℝˢ) ∧
    z.toll s p + z.fare p n.shift - z.fare p m.shift ≤ z.fare p (z.gapBill s p m n) ∧
    z.fare p (z.gapBill s p m n) ≤
      max (z.toll s p + z.fare p n.shift - z.fare p m.shift) 0 + p.log / z.n :=
  z.fare_step_trigger p _

set_option maxHeartbeats 4000000 in
theorem mod_gapBill {s p m n} (hs : z.Live s) (_hp : z.Has p)
    (hm : z.Valid m) (hn : z.Valid n) :
    z.d.Mod (z.load (z.gapBill s p m n)) := by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 : (Hy ℤ) := hnatCast (gapBill z s p m n)
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                let q6 := z.toSettings
                                                let q7 := Scale.v q6.sharp
                                                let q8 := Tropic.Step.one q5
                                                have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q7 (hnatCast q6.T) q8) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q6))
                                                have q11 := fun (q3 : (Tropic.Good q5 false false (hnatCast q6.T ^ 4) :)) => have q10 := (@Iff.mp (Tropic.Good q5 false false (hnatCast q6.T ^ 4) :) (Tropic.Good q5 false false
                                                  (hnatCast q6.T)) (@Tropic.Step.pow_zero_link q5 _ _ 3 rfl) q3 :); (Tropic.Step.cmp_z _ _ _ _ q9 q10 :)
                                                let q12 : (Hy ℝ) := hnatCast q6.n
                                                let q13 := Tropic.Op.inv q5 q12
                                                let q14 : (Hy ℝ) := hintCast q2
                                                let q15 := HPrime.log p
                                                let q16 := q14 * q15
                                                let q17 := q16 / q12
                                                let q18 := q15 / q12
                                                have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q20 := Tropic.Op.inv q5 2
                                                let q21 := toll z s p + fare z p (Mode.shift n) - fare z p (Mode.shift m)
                                                let q22 := max q21 0
                                                let q23 := Tropic.Step.zero q5
                                                let q24 := Tropic.Op.sub q5 q22 q23
                                                let q25 := q22 + q18
                                                let q26 : (Hy ℝ) := hintCast (hnatCast (ratioBill z s))
                                                let q27 := q26 * q15
                                                let q28 := q27 / q12
                                                let q29 := q26 / q12
                                                let q30 := Scale.v (d z)
                                                let q31 : (Hy ℝ) := hintCast (Mode.shift n)
                                                let q32 : (Hy ℝ) := hintCast (Mode.shift m)
                                                let q33 := 2 * (Slot.t s + 1 / q12)
                                                let q34 := NF.diff z.k p + q15
                                                let q35 := NF.rd z.k
                                                let q36 := Scale.v q6.h
                                                let q37 := Tropic.Op.sub q5 (NF.diff z.k p) q35
                                                let q38 : (Tropic.Basis q5) := { base := 51, env := Tropic.fork q5 28 (Tropic.fork q5 13 (Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1
                                                                                   (fun h => q12) fun h => q8)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q13) fun h => q14) (Tropic.fork q5 5 (fun h => q14 / q12) fun h => q15)))
                                                                                   (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q16) (Tropic.fork q5 8 (fun h => q17) fun h => q18)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h =>
                                                                                   hnatCast q6.T) fun h => 1 / 2) (Tropic.fork q5 12 (fun h => q20) fun h => Tropic.Op.sub q5 (1 / 2) q15)))) (Tropic.fork q5 20 (Tropic.fork q5 16
                                                                                   (Tropic.fork q5 14 (fun h => q24) (Tropic.fork q5 15 (fun h => q23) fun h => q22)) (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q25) fun h =>
                                                                                   Tropic.Op.sub q5 q17 q25) (Tropic.fork q5 19 (fun h => q26) fun h => q27))) (Tropic.fork q5 24 (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h =>
                                                                                   q29) (Tropic.fork q5 23 (fun h => 1 / q12) fun h => Slot.t s)) (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => Slot.t s + 1 / q12) fun h =>
                                                                                   Tropic.Op.sub q5 q29 (Slot.t s + 1 / q12)) (Tropic.fork q5 27 (fun h => Tropic.Op.sub q5 (Slot.t s) (slotCap z)) fun h => slotCap z))))) (Tropic.fork q5 42
                                                  (Tropic.fork q5 35 (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => Tropic.Step.cost q5 (slotCap z)) (Tropic.fork q5 30 (fun h => floorWide z) fun h => Tropic.Step.cost q5 (floorWide z)))
                                                  (Tropic.fork q5 33 (Tropic.fork q5 32 (fun h => q30) fun h => Tropic.Step.cost q5 q30) (Tropic.fork q5 34 (fun h => q31) fun h => q31 / q12))) (Tropic.fork q5 38 (Tropic.fork q5 36 (fun h =>
                                                  q31 * q15) (Tropic.fork q5 37 (fun h => q31 * q15 / q12) fun h => q32)) (Tropic.fork q5 40 (Tropic.fork q5 39 (fun h => q32 / q12) fun h => q32 * q15) (Tropic.fork q5 41 (fun h =>
                                                  q32 * q15 / q12) fun h => hintCast (hnatCast (sepBill z s p)) * q15 / q12)))) (Tropic.fork q5 49 (Tropic.fork q5 45 (Tropic.fork q5 43 (fun h => fare z p (hnatCast
                                                  (ratioBill z s)) + fare z p (hnatCast (sepBill z s p))) (Tropic.fork q5 44 (fun h => toll z s p + fare z p (Mode.shift n)) fun h => q21)) (Tropic.fork q5 47 (Tropic.fork q5 46 (fun h =>
                                                  Tropic.Op.sub q5 q22 q21) fun h => Tropic.Op.sub q5 (hintCast (hnatCast (sepBill z s p)) * q15 / q12) (q33 * q34)) (Tropic.fork q5 48 (fun h => q33 * q34) fun h => q33))) (Tropic.fork q5 53
                                                  (Tropic.fork q5 51 (Tropic.fork q5 50 (fun h => q34) fun h => q35) (Tropic.fork q5 52 (fun h => q6.bar) fun h => q36)) (Tropic.fork q5 55 (Tropic.fork q5 54 (fun h =>
                                                  Tropic.Step.cost q5 q36) fun h => Scale.v q6.G) (Tropic.fork q5 56 (fun h => NF.diff z.k p) fun h => q37))))) }
                                                have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl)
                                                have q40 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q39) 5
                                                have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q7 q12 (hnatCast q6.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q6))
                                                have q42 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q38 1 q12 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q41)
                                                have q43 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q42)
                                                let q44 := Tropic.Step.two q5
                                                have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q44 (Scale.v q6.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q6))
                                                have q46 := Tropic.Step.cmp_link q5 q7 (Scale.v q6.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G q6))) (Tropic.Step.cmp_z _ _ _ _ q45)
                                                have q52 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q8 2) (Tropic.Op.oneRow q5)
                                                have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q38 11 (1 / 2) 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 12 q20 51 rfl rfl) _ _ q52
                                                have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.radd q5 q38 _ _ (@Tropic.spot_intro q5 q38 13 _ 51 rfl rfl) q15 _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 11 (1 / 2) 51 rfl rfl) (@Tropic.Op.subRow q5 _ q15))
                                                have q56 := Tropic.spot_intro q5 q38 13 (Tropic.Op.sub q5 (1 / 2) q15) 51 rfl rfl
                                                have q57 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) q15)) (Tropic.Op.leSub q5 (1 / 2) q15) (And.left (HPrime.log_bounds p))
                                                have q60 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                                have q62 := fun (q51 : ¬Tropic.Promo q5 true q20 q15) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) q51 :); have q58 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q56 q57) :);
                                                  have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q54) _ q58 :);
                                                  (Tropic.Lin.finish q5 q38 true q20 true (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.spot_intro q5 q38 12 q20 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 12)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))) q59 0 (@Tropic.checked q5 q38 _ 51 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q60) :)
                                                have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                                have q66 := fun (q64 : Tropic.Good q5 false false q20) => Tropic.Op.scalePos _ _ _ _ q60 (Tropic.Step.of_zero _ _ true q64)
                                                have q74 := fun (q72 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_z _ _ _ _ q41 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q12 q13 rfl _ _) q72)
                                                have q78 := Tropic.Step.prod_nz q5 q15 q13 q18 (Tropic.Op.divRow q5 q15 q12) (Tropic.Step.cmp_link _ q44 _ _ q63 q66) q74
                                                have q79 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 9 q18 51 rfl rfl)
                                                  (Tropic.Op.divRow q5 q15 q12) q78
                                                have q80 := Tropic.Mag.ofUnit _ _ q7 _ q79
                                                have q81 := Tropic.Mag.ofUnit _ _ q7 _ (@Tropic.Mag.negUnit q5 q38 _ (@Tropic.Mag.ofPow q5 q38 _ _ (@Tropic.spot_intro q5 q38 10 _ 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 0 _ 51 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q5 q7 _ q8 q9)))
                                                have q83 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 15 q23 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 16 q22 51 rfl rfl)
                                                  (Tropic.Op.subRow q5 q22 q23)
                                                have q84 := Tropic.Lin.rzPlus _ _ _ q83 _ (@Tropic.Lin.rzPlus q5 q38 _ (@Tropic.Lin.radd q5 q38 q22 _ (Tropic.spot_intro q5 q38 16 q22 51 rfl rfl) q18 _
                                                  (Tropic.spot_intro q5 q38 9 q18 51 rfl rfl) q25 _ (@Tropic.spot_intro q5 q38 17 q25 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q38 _ _ (@Tropic.spot_intro q5 q38 18 _ 51 rfl rfl) q25 _
                                                  (@Tropic.spot_intro q5 q38 17 q25 51 rfl rfl) q17 _ (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) (@Tropic.Op.subRow q5 q17 q25)))
                                                have q85 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q23)
                                                have q86 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q5 q38 15 q23 51 rfl rfl) q85
                                                have q87 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q84) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))) q86
                                                let q89 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q30 (slotCap z)) (floorWide z)
                                                let q90 := Scale.v q6.u
                                                have q94 := Tropic.spot_intro q5 q38 29 (Tropic.Step.cost q5 (slotCap z)) 51 rfl rfl
                                                have q95 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ (@Tropic.Mag.leftMark q5 _ q89 q90 (@Tropic.Mag.rootMark q5 _)))
                                                have q97 := Tropic.spot_intro q5 q38 28 (slotCap z) 51 rfl rfl
                                                have q98 := @Iff.mp _ (¬Tropic.Cmp q5 q90 (slotCap z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                have q99 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q89 q90)
                                                have q100 := Tropic.Mag.weak _ _ _ q44 _ _ q97 _ _ q94 (Tropic.Step.cost_lb q5 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q98) q99
                                                have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q38 _ _ (@Tropic.spot_intro q5 q38 43 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 37 _ 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 44 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q5 q38 _ (@Tropic.Lin.radd q5 q38 q21 _ (@Tropic.spot_intro q5 q38 45 q21 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 41 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 44 _ 51 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q38 q28 _ (@Tropic.spot_intro q5 q38 21 q28 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 42 _ 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 43 _ 51 rfl rfl) rfl) _ q102
                                                have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q38 _ _ (@Tropic.spot_intro q5 q38 46 _ 51 rfl rfl) q21 _ (@Tropic.spot_intro q5 q38 45 q21 51 rfl rfl) q22 _
                                                  (Tropic.spot_intro q5 q38 16 q22 51 rfl rfl) (@Tropic.Op.subRow q5 q22 q21)) _ (@Tropic.Lin.rzPlus q5 q38 _ (@Tropic.Lin.rzNeg q5 q38 _ q83) _ (@Tropic.Lin.radd q5 q38 _ _
                                                  (@Tropic.spot_intro q5 q38 47 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 42 _ 51 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                have q105 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q104)
                                                have q106 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q23)
                                                have q107 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q5 q38 15 q23 51 rfl rfl) q106
                                                have q108 := Tropic.Lin.plus _ _ _ _ _ q105 (Tropic.Pack.spot (Nat.pow 51 15)) q107
                                                have q118 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q89 _ _ (@Tropic.Mag.rootMark q5 q89))
                                                have q119 := Tropic.Mag.weak _ _ _ q44 _ _ q97 _ _ q94 (Tropic.Step.cost_lb q5 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q5 q89)
                                                have q128 := Tropic.spot_intro q5 q38 24 (Slot.t s) 51 rfl rfl
                                                have q130 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q38 _ _ (@Tropic.spot_intro q5 q38 23 _ 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) 1 1
                                                  (@Tropic.Op.scaleMul q5 q8 q13 _ 1 1 (@Tropic.Op.divRow q5 q8 q12) (Tropic.Op.oneRow q5)))
                                                have q131 := Tropic.Lin.rzPlus _ _ _ q130 _ (@Tropic.Lin.rzPlus q5 q38 _ (@Tropic.Lin.radd q5 q38 _ _ q128 _ _ (@Tropic.spot_intro q5 q38 23 _ 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 25 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q38 _ _ (@Tropic.spot_intro q5 q38 26 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 25 _ 51 rfl rfl) q29 _
                                                  (Tropic.spot_intro q5 q38 22 q29 51 rfl rfl) (@Tropic.Op.subRow q5 q29 _)))
                                                have q145 := Tropic.spot_intro q5 q38 26 (Tropic.Op.sub q5 q29 (Slot.t s + 1 / q12)) 51 rfl rfl
                                                have q146 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q29 (Slot.t s + 1 / q12))) (@Tropic.Op.leSub q5 q29 _) (@And.right _ _ (@ratioBill_load z s))
                                                have q152 := fun (q150 : ¬Tropic.Good q5 true false q15) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) (Tropic.Step.sign_cover _ _ q150)
                                                have q156 := fun (q154 : ¬Tropic.Good q5 true false q13) => @Iff.mp (q12 > 0) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q23 q12) (@And.left _ _ (@Settings.on_n q6)) (@Iff.mp _ _
                                                  (@Tropic.Step.inv_good q5 q12 q13 rfl _ _) (@Tropic.Step.sign_cover q5 q13 q154))
                                                have q166 := Tropic.spot_intro q5 q38 27 (Tropic.Op.sub q5 (Slot.t s) (slotCap z)) 51 rfl rfl
                                                have q167 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) (slotCap z))) (Tropic.Op.leSub q5 (Slot.t s) (slotCap z)) (And.right (@And.right _ _ hs))
                                                have q168 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q166 q167
                                                have q172 := fun (q165 : ¬Tropic.Promo q5 true (Slot.t s) (slotCap z)) => have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28)))
                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q97 q165) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27))) q168 :); have q170 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q38 _ _ _
                                                  (@Tropic.Lin.radd q5 q38 _ _ (@Tropic.spot_intro q5 q38 27 _ 51 rfl rfl) _ _ q97 _ _ q128 (@Tropic.Op.subRow q5 _ _))) _ q169 :);
                                                  (Tropic.Lin.finish q5 q38 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 51 24)) q128 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 27))
                                                     (Tropic.Pack.spot (Nat.pow 51 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 51 27))))) q170 0 (@Tropic.checked q5 q38 _ 51 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q23 _) (@Slot.t_pos s)) :)
                                                have q173 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q172)
                                                have q176 := fun (q174 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q23 (Slot.t s)) (Slot.t_pos s)
                                                  (Tropic.Step.of_zero q5 (Slot.t s) true q174)
                                                have q177 := Tropic.Mag.weak _ _ _ q44 _ _ q128 _ _ q97 q173 q176 (Tropic.Mag.twoMark q5 q89)
                                                have q181 := Tropic.spot_intro q5 q38 30 (floorWide z) 51 rfl rfl
                                                have q182 := @Iff.mp _ (¬Tropic.Cmp q5 (slotCap z) (floorWide z) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                have q183 := Tropic.spot_intro q5 q38 31 (Tropic.Step.cost q5 (floorWide z)) 51 rfl rfl
                                                have q184 := Tropic.Mag.marked _ _ _ _ _ q183 (@Tropic.Mag.rightMark q5 q89 _ _ (@Tropic.Mag.rootMark q5 q89))
                                                have q185 := @Iff.mp _ (¬Tropic.Cmp q5 q90 (floorWide z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                have q186 := Tropic.Mag.weak _ _ _ q44 _ _ q181 _ _ q183 (Tropic.Step.cost_lb q5 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q185) (Tropic.Mag.twoMark q5 q89)
                                                have q187 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q89 _ q39) _ (Tropic.Mag.plus _ _ _ _ q184 _ q186)
                                                have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ q181 q182 q46 _ q187 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q189 := @Iff.mp _ (¬Tropic.Cmp q5 (floorWide z) q30 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                have q190 := Tropic.spot_intro q5 q38 33 (Tropic.Step.cost q5 q30) 51 rfl rfl
                                                have q191 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q89 _ _ (@Tropic.Mag.rootMark q5 q89))
                                                have q192 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q5 q38 32 q30 51 rfl rfl) _ _ q190 (Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q189) (Tropic.Mag.twoMark q5 q89)
                                                have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q190 q191) _ q192
                                                have q194 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q89 _ q39) _ q193
                                                have q195 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 32 q30 51 rfl rfl) q189 q46 _ q194 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q207 := Tropic.spot_intro q5 q38 36 (q31 * q15) 51 rfl rfl
                                                have q231 := Tropic.spot_intro q5 q38 40 (q32 * q15) 51 rfl rfl
                                                have q252 := Tropic.spot_intro q5 q38 47 (Tropic.Op.sub q5 (hintCast (hnatCast (sepBill z s p)) * q15 / q12) (q33 * q34)) 51 rfl rfl
                                                have q253 := @Iff.mp (fare z p (hnatCast (sepBill z s p)) ≤ q33 * q34) (Tropic.Good q5 true true (Tropic.Op.sub q5 (hintCast (hnatCast (sepBill z s p)) * q15 / q12) (q33 * q34)))
                                                  (@Tropic.Op.leSub q5 _ _) (@And.right _ _ (@sepBill_le z s p))
                                                have q267 := Tropic.spot_intro q5 q38 56 (NF.diff z.k p) 51 rfl rfl
                                                have q268 := Tropic.Lin.ofGood _ _ true q37 false _ _ q267 (NF.diff_nonneg z.k p)
                                                have q274 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q38 _ (@Tropic.Lin.radd q5 q38 _ _ q267 q15 _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) q34 _
                                                  (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q38 _ (@Tropic.Lin.radd q5 q38 q37 _ (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) q35 _
                                                  (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) _ _ q267 (@Tropic.Op.subRow q5 _ q35)))
                                                have q281 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q38 _ (@Tropic.Lin.radd q5 q38 _ _ q128 _ _ (@Tropic.spot_intro q5 q38 23 _ 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 25 _ 51 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzNeg q5 q38 _ (@Tropic.Lin.rscale q5 q38 q33 _ (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 25 _ 51 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ _ q33 1 2 rfl (Tropic.Op.castRow q5 2))))
                                                have q282 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q38 _ q130 2) _ q281
                                                have q287 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q90) q30) (Scale.v q6.r)) q36) _ (@Tropic.Mag.negUnit q5 q38 _
                                                  (@Tropic.Mag.ofPow q5 q38 _ _ (@Tropic.spot_intro q5 q38 10 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 0 _ 51 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q5 q7 _ q8 q9)))
                                                have q316 := Tropic.spot_intro q5 q38 10 (hnatCast q6.T) 51 rfl rfl
                                                have q317 := Tropic.Mag.strong _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q90) q30) (Scale.v q6.r)) q36) _ _ _
                                                  (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ q316 q9 q46
                                                have q319 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q90) q30) (Scale.v q6.r)) q36)
                                                have q320 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q319)
                                                have q321 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q320)
                                                have q324 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q38 12 q20 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ q60
                                                have q325 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q38 _ q53 2) _ (@Tropic.Lin.rzTimes q5 q38 _ (@Tropic.Lin.radd q5 q38 _ _ q56 q15 _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 11 (1 / 2) 51 rfl rfl) (@Tropic.Op.subRow q5 _ q15)) 2)
                                                have q326 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q324 _ q325)
                                                have q329 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))) (@Tropic.Lin.ofGood q5 q38 _ q8 _ _ _ q56 q57) 2
                                                have q332 := fun (q323 : ¬Tropic.Cmp q5 q44 q8 q15) => have q327 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) q323 :);
                                                  have q328 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) q327 2 :); have q330 := (Tropic.Lin.plus _ _ _ _ _ q326 _
                                                  (Tropic.Lin.plus _ _ _ _ _ q328 _ q329) :); (Tropic.Lin.finish q5 q38 true q8 true (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 51 2)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                 (Nat.pow 51 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 12)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 51 11)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) 2) (Tropic.Pack.times
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))) 2))) q330 0 (@Tropic.checked q5 q38 _ 51 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                have q333 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q90) q30) (Scale.v q6.r)) q36)
                                                have q334 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) (Classical.byContradiction q332) q46 q333
                                                have q339 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ q39) _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.marked q5 q38 _ q30 _ q190 (@Tropic.Mag.rightMark q5 _ _ q30 q320)) _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q30 _ (Tropic.spot_intro q5 q38 32 q30 51 rfl rfl) _ _ q190 (Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q189) q333))
                                                have q340 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 32 q30 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                  (@gaps_d z))) q46 _ q339 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q341 := @Iff.mp _ (¬Tropic.Cmp q5 q90 q6.bar q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q6)))
                                                have q342 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 52 q6.bar 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) (@And.right _ _ (@Settings.on_r q6))
                                                  (Tropic.Step.cmp_z _ _ _ _ q341) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q319))
                                                have q343 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 52 q6.bar 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@gaps_d z))) q46 _ q342 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q345 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q6.r) q36 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q6))
                                                have q346 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q5 q38 53 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 54 _ 51 rfl rfl) (Tropic.Step.cost_lb q5 q36)
                                                  (Tropic.Step.cmp_z _ _ _ _ q345) q333
                                                have q347 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q38 _ q36 _ (@Tropic.spot_intro q5 q38 54 _ 51 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q36 q319)) _ q346
                                                have q348 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ q39) _ q347
                                                have q349 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 53 q36 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@Settings.on_h q6))) q46 _ q348 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q350 := Tropic.spot_intro q5 q38 55 (Scale.v q6.G) 51 rfl rfl
                                                have q351 := @Iff.mp _ (¬Tropic.Cmp q5 q36 (Scale.v q6.G) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q6)))
                                                have q352 := Tropic.Mag.weak _ _ _ _ _ _ q350 _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) (@And.right _ _ (@And.right _ _ (@Settings.on_G q6))) (Tropic.Step.cmp_z _ _ _ _ q45)
                                                  (@Tropic.Mag.leftMark q5 _ q7 q90 (Tropic.Mag.leftMark _ _ _ _ q320))
                                                have q353 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ q350 q351 q46 _ q352 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q398 := Tropic.Mag.marked _ _ _ _ _ q183 (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.leftMark q5 _ q89 q90 (@Tropic.Mag.rootMark q5 _)))
                                                have q399 := Tropic.Mag.plus _ _ _ _ q398 _ (@Tropic.Mag.weak q5 q38 _ q44 _ _ q181 _ _ q183 (Tropic.Step.cost_lb q5 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q185) q99)
                                                have q400 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ q39) _ q399
                                                have q401 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ q181 q182 q46 _ q400 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q402 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ (@Tropic.Mag.leftMark q5 _ q89 q90 (@Tropic.Mag.rootMark q5 _)))
                                                have q403 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q190 q402) _ (@Tropic.Mag.weak q5 q38 _ q44 q30 _ (Tropic.spot_intro q5 q38 32 q30 51 rfl rfl) _ _ q190
                                                  (Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q189) q99)
                                                have q404 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ q39) _ q403
                                                have q405 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 32 q30 51 rfl rfl) q189 q46 _ q404 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q407 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 32 q30 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                  (@gaps_d z))) q46 _ q404 (@Tropic.checked q5 q38 _ 51 rfl rfl)
                                                have q433 := @Iff.mp (fare z p q2 ≤ q25) (Tropic.Good q5 true true (Tropic.Op.sub q5 q17 q25)) (Tropic.Op.leSub q5 q17 q25) (@And.right _ _ (@And.right _ _ (@gapBill_fare z s p m n)))
                                                have q434 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q5 q38 18 _ 51 rfl rfl) q433
                                                have q438 := Tropic.Step.prod_sign q5 q14 q15 q16 rfl false false (@And.left _ _ (@gapBill_fare z s p m n)) (Classical.byContradiction q152)
                                                have q439 := Tropic.Step.prod_sign q5 q16 q13 q17 (Tropic.Op.divRow q5 q16 q12) false false q438 (Classical.byContradiction q156)
                                                have q447 := Tropic.spot_intro q5 q38 0 ((hnatCast q6.T ^ 4 : (Obj.El (fixed ℝ))) :) 51 rfl rfl
                                                have q448 := Tropic.checked q5 q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 2)) 5) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.spot
                                                  (Nat.pow 51 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.spot (Nat.pow 51 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.spot (Nat.pow 51 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 10)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 51 8))))))))) 51 rfl rfl
                                                have q450 := fun (q1 : ¬Scale.Mod (d z) (load z q2)) => have q47 := (Tropic.Mag.strong _ _ q7 _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) q1 q46 :); have q50 := (fun (q48 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_z q5 q30 (q14 / q12) q8 q1
                                                  (@Tropic.Step.prod_left q5 q14 q13 _ (@Tropic.Op.divRow q5 q14 q12) q48) :); have q67 := (Tropic.Step.prod_nz q5 q14 q15 q16 rfl q50 (Tropic.Step.cmp_link _ q44 _ _ q63 q66) :);
                                                  have q68 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 7 q16 51 rfl rfl) rfl q67 :);
                                                  have q69 := (Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q68) :); have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q7 _ (@Tropic.Mag.ofMul q5 q38 q14 _
                                                  (@Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) (@Tropic.Op.divRow q5 q14 q12)
                                                  (@Tropic.Step.cmp_z q5 q30 _ q8 q1))) _ (Tropic.Mag.plus _ _ _ _ q47 _ q69) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q43) _ q70 :);
                                                  have q75 := (Tropic.Step.prod_nz _ q16 _ q17 (Tropic.Op.divRow q5 q16 q12) q67 q74 :); have q76 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 7 q16 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) (Tropic.Op.divRow q5 q16 q12) q75 :); have q77 := (Tropic.Mag.ofUnit _ _ q7 _
                                                  (Tropic.Mag.negUnit _ _ _ q76) :); have q91 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q89 q90) _ (@Tropic.Mag.ofMul q5 q38 q14 _ (Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) q13 _
                                                  (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) (@Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.cmp_z q5 q30 _ q8 q1)) :);
                                                  have q92 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q89 q90) _ (Tropic.Mag.negUnit _ _ _ q68) :); have q93 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ q39) _
                                                  (Tropic.Mag.plus _ _ _ _ q91 _ q92) :); have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ (Tropic.Mag.negUnit _ _ _ q76)) _ (Tropic.Mag.marked _ _ _ _ _ q94 q95) :);
                                                  have q133 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.ofUnit q5 q38 q7 _ (@Tropic.Mag.ofMul q5 q38 q14 _ (Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) q13 _
                                                  (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) (@Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.cmp_z q5 q30 _ q8 q1))) :);
                                                  have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q89 _ (@Tropic.Mag.ofMul q5 q38 q14 _ (Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) q13 _
                                                  (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) (@Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.cmp_z q5 q30 _ q8 q1))) _
                                                  (@Tropic.Mag.ofUnit q5 q38 q89 _ (Tropic.Mag.negUnit _ _ _ q68)) :); have q277 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q89 _ q39) _ q276 :);
                                                  have q278 := (Tropic.Mag.plus _ _ _ _ q277 _ (@Tropic.Mag.plus q5 q38 q89 _ (@Tropic.Mag.ofUnit q5 q38 q89 _ (Tropic.Mag.negUnit _ _ _ q76)) _ (@Tropic.Mag.plus q5 q38 q89 _
                                                  (Tropic.Mag.marked _ _ _ _ _ q94 q118) _ q119)) :); have q284 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q90) q30)
                                                  (Scale.v q6.r)) q36) _ (@Tropic.Mag.ofMul q5 q38 q14 _ (Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) (@Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.cmp_z q5 q30 _ q8 q1)) :); have q285 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5
                                                  (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q90) q30) (Scale.v q6.r)) q36) _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) q1 q46 :);
                                                  have q286 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.times q5 q38 _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ q39) 5) _ (@Tropic.Mag.ofUnit q5 q38 _ _
                                                  (Tropic.Mag.negUnit _ _ _ q42))) _ (Tropic.Mag.plus _ _ _ _ q284 _ q285) :); have q314 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.times q5 q38 _ _
                                                  (@Tropic.Mag.ofUnit q5 q38 _ _ q39) 5) _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ (Tropic.Mag.negUnit _ _ _ q42)) _ q284)) _ (@Tropic.Mag.plus q5 q38 _ _
                                                  (@Tropic.Mag.plus q5 q38 _ _ q285 _ (@Tropic.Mag.ofUnit q5 q38 _ _ (Tropic.Mag.negUnit _ _ _ q68))) _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.ofUnit q5 q38 _ _
                                                  (Tropic.Mag.negUnit _ _ _ q76)) _ q287)) :); have q430 := (fun (q88 : Tropic.Cmp q5 q44 q17 q24) => have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75 (Tropic.Mag.twoMark q5 q7) :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q38 q7 _ (@Tropic.Mag.strong q5 q38 q7 q7 q8 _
                                                  (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 10 _ 51 rfl rfl) q9 q46) 4) _ q137 :); have q197 := (fun (q109 : Tropic.Promo q5 true q24 q28) => have q113 := (fun
                                                  (q110 : Tropic.Good q5 false false q27) => have q111 := (Tropic.Step.prod_left q5 q27 q13 q28 (Tropic.Op.divRow q5 q27 q12) q110 :); (Tropic.Step.cmp_link _ q44 _ _
                                                  (Tropic.Step.promo_cmp _ _ _ _ q109) (Tropic.Step.cmp_link _ _ _ _ q88 q75) q111 :) :); have q114 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 19 q26 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 20 q27 51 rfl rfl) rfl q113 :); have q115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q89 _
                                                  (@Tropic.Mag.ofMul q5 q38 q14 _ (Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl)
                                                  (@Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.cmp_z q5 q30 _ q8 q1))) _ (Tropic.Mag.ofUnit _ _ q89 _ q114) :); have q116 := (Tropic.Mag.plus _ _ _ _
                                                  (Tropic.Mag.ofUnit _ _ q89 _ q39) _ q115 :); have q117 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q89 _ (@Tropic.Mag.ofMul q5 q38 q27 _
                                                  (Tropic.spot_intro q5 q38 20 q27 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) q28 _ (Tropic.spot_intro q5 q38 21 q28 51 rfl rfl) (Tropic.Op.divRow q5 q27 q12)
                                                  (@Tropic.Step.cmp_link q5 q44 q24 q28 (Tropic.Step.promo_cmp _ _ _ _ q109) (Tropic.Step.cmp_link _ _ _ _ q88 q75)))) _ (@Tropic.Mag.plus q5 q38 q89 _ (@Tropic.Mag.ofUnit q5 q38 q89 _
                                                  (Tropic.Mag.negUnit _ _ _ q68)) _ (@Tropic.Mag.ofUnit q5 q38 q89 _ (Tropic.Mag.negUnit _ _ _ q76))) :); have q123 := (fun (q120 : Tropic.Good q5 false false q26) =>
                                                  have q121 := (Tropic.Step.prod_left q5 q27 q13 q28 (Tropic.Op.divRow q5 q27 q12) (Tropic.Step.prod_left q5 q26 q15 q27 rfl q120) :); (Tropic.Step.cmp_link _ q44 _ _
                                                  (Tropic.Step.promo_cmp _ _ _ _ q109) (Tropic.Step.cmp_link _ _ _ _ q88 q75) q121 :) :); have q124 := (Tropic.Step.prod_nz q5 q26 q13 q29 (Tropic.Op.divRow q5 q26 q12) q123 q74 :);
                                                  have q125 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 19 q26 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 22 q29 51 rfl rfl)
                                                  (Tropic.Op.divRow q5 q26 q12) q124 :); have q126 := (Tropic.Mag.ofUnit _ _ q89 _ (Tropic.Mag.negUnit _ _ _ q125) :); have q127 := (Tropic.Mag.plus _ _ _ _
                                                  (Tropic.Mag.marked _ _ _ _ _ q94 q118) _ (Tropic.Mag.plus _ _ _ _ q119 _ q126) :); have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q7 _ (@Tropic.Mag.ofMul q5 q38 q27 _
                                                  (Tropic.spot_intro q5 q38 20 q27 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) q28 _ (Tropic.spot_intro q5 q38 21 q28 51 rfl rfl) (Tropic.Op.divRow q5 q27 q12)
                                                  (@Tropic.Step.cmp_link q5 q44 q24 q28 (Tropic.Step.promo_cmp _ _ _ _ q109) (Tropic.Step.cmp_link _ _ _ _ q88 q75)))) _ q69 :); have q135 := (Tropic.Mag.plus _ _ _ _
                                                  (@Tropic.Mag.plus q5 q38 q7 _ q47 _ (@Tropic.Mag.ofUnit q5 q38 q7 _ q114)) _ q134 :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q133) _ q135 :); have q142 := (fun
                                                  (q132 : Tropic.Cmp q5 q44 q29 q13) => have q139 := (Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.plus q5 q38 q7 _ (@Tropic.Mag.weak q5 q38 q7 q44 q24 _
                                                  (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q28 _ (Tropic.spot_intro q5 q38 21 q28 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q109) (Tropic.Step.cmp_link _ _ _ _ q88 q75)
                                                  (Tropic.Mag.twoMark q5 q7)) _ (@Tropic.Mag.weak q5 q38 q7 q44 q29 _ (Tropic.spot_intro q5 q38 22 q29 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) q132 q124
                                                  (Tropic.Mag.twoMark q5 q7))) :); have q140 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 q7 _ q77 _ (@Tropic.Mag.plus q5 q38 q7 _ q81 _ (@Tropic.Mag.ofUnit q5 q38 q7 _
                                                  (Tropic.Mag.negUnit _ _ _ q125)))) _ q139 :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q38 0 _ 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 1 q12 51 rfl rfl) q41 q11 _ (Tropic.Mag.plus _ _ _ _ q136 _ q140) (@Tropic.checked q5 q38 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q141 :) :);
                                                  have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q131)
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))) q143 :); have q158 := (fun (q149 : ¬Tropic.Good q5 true false q26) => have q153 := (Tropic.Step.prod_sign q5 q26 q15 q27 rfl true false
                                                  (Tropic.Step.sign_cover _ _ q149) (Classical.byContradiction q152) :); have q157 := (Tropic.Step.prod_sign q5 q27 q13 q28 (Tropic.Op.divRow q5 q27 q12) true false q153
                                                  (Classical.byContradiction q156) :); (Tropic.Step.promo_sign _ _ _ _ q109 q157 :) :); have q159 := (Tropic.Step.prod_sign q5 q26 q13 q29 (Tropic.Op.divRow q5 q26 q12) false false
                                                  (Classical.byContradiction q158) (Classical.byContradiction q156) :); have q161 := (fun (q148 : Tropic.Good q5 true true q29) => Tropic.Step.prod_nz q5 q26 q13 q29
                                                  (Tropic.Op.divRow q5 q26 q12) q123 q74 (Tropic.Step.sign_zero _ _ q159 q148) :); have q163 := (fun (q129 : ¬Tropic.Cmp q5 q44 q29 (Slot.t s)) => have q147 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q128 q129) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26)))
                                                  (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q145 q146) :); (Tropic.Lin.finish q5 q38 true q29 true (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.spot_intro q5 q38 22 q29 51 rfl rfl) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 51 3)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))))))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26)))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q144 _ q147) 0 (@Tropic.checked q5 q38 _ 51 rfl rfl) q161 :) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 22 q29 51 rfl rfl) _ _ q128
                                                  (Classical.byContradiction q163) q124 (Tropic.Mag.twoMark q5 q89) :); have q178 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 q89 _ (@Tropic.Mag.weak q5 q38 q89 q44 q17 _
                                                  (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75 (Tropic.Mag.twoMark q5 q89)) _ (@Tropic.Mag.weak q5 q38 q89 q44 q24 _
                                                  (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q28 _ (Tropic.spot_intro q5 q38 21 q28 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q109) (Tropic.Step.cmp_link _ _ _ _ q88 q75)
                                                  (Tropic.Mag.twoMark q5 q89))) _ (Tropic.Mag.plus _ _ _ _ q164 _ q177) :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q116 _ q117) _
                                                  (Tropic.Mag.plus _ _ _ _ q127 _ q178) :); have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) q1 q46 _ q179 (@Tropic.checked q5 q38 _ 51 rfl rfl) :); have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q180 q188) q195 :);
                                                  (Tropic.Mag.finish _ _ q196 :) :); have q198 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q38 21 q28 51 rfl rfl) q197 :); have q220 := (fun (q199 : Tropic.Promo q5 true q24
                                                  (q31 * q15 / q12)) => have q202 := (fun (q200 : Tropic.Good q5 false false q31) => Tropic.Step.cmp_link _ q44 _ _ (@Tropic.Step.promo_cmp q5 q24 _ _ q199)
                                                  (Tropic.Step.cmp_link _ _ _ _ q88 q75) (@Tropic.Step.prod_left q5 _ q13 _ (@Tropic.Op.divRow q5 _ q12) (@Tropic.Step.prod_left q5 q31 q15 _ rfl q200)) :);
                                                  have q203 := (Tropic.Step.prod_nz q5 q31 q13 (q31 / q12) (Tropic.Op.divRow q5 q31 q12) q202 q74 :); have q204 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 34 q31 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 35 _ 51 rfl rfl) (Tropic.Op.divRow q5 q31 q12) q203 :); have q205 := (Tropic.Mag.ofUnit _ _ q30 _
                                                  (Tropic.Mag.negUnit _ _ _ q204) :); have q206 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q30 _ (@Tropic.Mag.ofMul q5 q38 q14 _ (Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) q13 _
                                                  (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) (@Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.cmp_z q5 q30 _ q8 q1))) _ q205 :); have q210 := (fun
                                                  (q208 : Tropic.Good q5 false false (q31 * q15)) => Tropic.Step.cmp_link _ q44 _ _ (@Tropic.Step.promo_cmp q5 q24 _ _ q199) (Tropic.Step.cmp_link _ _ _ _ q88 q75)
                                                  (@Tropic.Step.prod_left q5 _ q13 _ (@Tropic.Op.divRow q5 _ q12) q208) :); have q211 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 34 q31 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) _ _ q207 rfl q210 :); have q212 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 q38 35 _ 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) hn q203 (Tropic.Mag.rootMark q5 q30) :); have q213 := (Tropic.Mag.ofUnit _ _ q30 _ q211 :); have q214 := (Tropic.Mag.plus _ _ _ _ q206 _
                                                  (Tropic.Mag.plus _ _ _ _ q212 _ q213) :); have q215 := (Tropic.Mag.ofUnit _ _ q30 _ (@Tropic.Mag.ofMul q5 q38 _ _ q207 q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 37 _ 51 rfl rfl) (@Tropic.Op.divRow q5 _ q12) (@Tropic.Step.cmp_link q5 q44 q24 _ (@Tropic.Step.promo_cmp q5 q24 _ _ q199)
                                                  (Tropic.Step.cmp_link _ _ _ _ q88 q75))) :); have q216 := (Tropic.Mag.plus _ _ _ _ q215 _ (@Tropic.Mag.ofUnit q5 q38 q30 _ (Tropic.Mag.negUnit _ _ _ q68)) :);
                                                  have q217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q30 _ (Tropic.Mag.negUnit _ _ _ q76)) _ (@Tropic.Mag.plus q5 q38 q30 _ (@Tropic.Mag.weak q5 q38 q30 q44 q17 _
                                                  (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75 (@Tropic.Mag.twoMark q5 q30)) _ (@Tropic.Mag.weak q5 q38 q30 q44 q24 _
                                                  (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 37 _ 51 rfl rfl) (@Tropic.Step.promo_cmp q5 q24 _ _ q199) (Tropic.Step.cmp_link _ _ _ _ q88 q75)
                                                  (@Tropic.Mag.twoMark q5 q30))) :); have q218 := (Tropic.Mag.plus _ _ _ _ q214 _ (Tropic.Mag.plus _ _ _ _ q216 _ q217) :); have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) q1 q46 _ q218 (@Tropic.checked q5 q38 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q219 :) :);
                                                  have q221 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q38 37 _ 51 rfl rfl) q220 :); have q222 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 21))) q198 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 37))) q221 :); have q244 := (fun (q223 : Tropic.Promo q5 false q24 (q32 * q15 / q12)) => have q226 := (fun
                                                  (q224 : Tropic.Good q5 false false q32) => Tropic.Step.cmp_link _ q44 _ _ (@Tropic.Step.promo_cmp q5 q24 _ _ q223) (Tropic.Step.cmp_link _ _ _ _ q88 q75) (@Tropic.Step.prod_left q5 _ q13 _
                                                  (@Tropic.Op.divRow q5 _ q12) (@Tropic.Step.prod_left q5 q32 q15 _ rfl q224)) :); have q227 := (Tropic.Step.prod_nz q5 q32 q13 (q32 / q12) (Tropic.Op.divRow q5 q32 q12) q226 q74 :);
                                                  have q228 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 38 q32 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 39 _ 51 rfl rfl)
                                                  (Tropic.Op.divRow q5 q32 q12) q227 :); have q229 := (Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q228) :); have q230 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q30 _
                                                  (@Tropic.Mag.ofMul q5 q38 q14 _ (Tropic.spot_intro q5 q38 4 q14 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl)
                                                  (@Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.cmp_z q5 q30 _ q8 q1))) _ q229 :); have q234 := (fun (q232 : Tropic.Good q5 false false (q32 * q15)) => Tropic.Step.cmp_link _ q44 _ _
                                                  (@Tropic.Step.promo_cmp q5 q24 _ _ q223) (Tropic.Step.cmp_link _ _ _ _ q88 q75) (@Tropic.Step.prod_left q5 _ q13 _ (@Tropic.Op.divRow q5 _ q12) q232) :);
                                                  have q235 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q38 38 q32 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) _ _ q231 rfl q234 :);
                                                  have q236 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 q38 39 _ 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) hm q227 (Tropic.Mag.rootMark q5 q30) :);
                                                  have q237 := (Tropic.Mag.ofUnit _ _ q30 _ q235 :); have q238 := (Tropic.Mag.plus _ _ _ _ q230 _ (Tropic.Mag.plus _ _ _ _ q236 _ q237) :); have q239 := (Tropic.Mag.ofUnit _ _ q30 _
                                                  (@Tropic.Mag.ofMul q5 q38 _ _ q231 q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 41 _ 51 rfl rfl) (@Tropic.Op.divRow q5 _ q12)
                                                  (@Tropic.Step.cmp_link q5 q44 q24 _ (@Tropic.Step.promo_cmp q5 q24 _ _ q223) (Tropic.Step.cmp_link _ _ _ _ q88 q75))) :); have q240 := (Tropic.Mag.plus _ _ _ _ q239 _
                                                  (@Tropic.Mag.ofUnit q5 q38 q30 _ (Tropic.Mag.negUnit _ _ _ q68)) :); have q241 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q30 _ (Tropic.Mag.negUnit _ _ _ q76)) _
                                                  (@Tropic.Mag.plus q5 q38 q30 _ (@Tropic.Mag.weak q5 q38 q30 q44 q17 _ (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75
                                                  (@Tropic.Mag.twoMark q5 q30)) _ (@Tropic.Mag.weak q5 q38 q30 q44 q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 41 _ 51 rfl rfl)
                                                  (@Tropic.Step.promo_cmp q5 q24 _ _ q223) (Tropic.Step.cmp_link _ _ _ _ q88 q75) (@Tropic.Mag.twoMark q5 q30))) :); have q242 := (Tropic.Mag.plus _ _ _ _ q238 _
                                                  (Tropic.Mag.plus _ _ _ _ q240 _ q241) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) q1 q46 _ q242 (@Tropic.checked q5 q38 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q243 :) :); have q245 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                  (@Tropic.spot_intro q5 q38 41 _ 51 rfl rfl) q244 :); have q248 := (fun (q246 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q22 q21)) => Tropic.Step.cmp_link _ _ _ _ q88 q75
                                                  (Tropic.Op.maxComp q5 q21 q23 q246) :); have q249 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q248) :); have q250 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _
                                                  (@Tropic.spot_intro q5 q38 46 _ 51 rfl rfl) q249 :); have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 41)) q245 (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 46))) q250 :); have q258 := (fun (q256 : Tropic.Good q5 true true q24) => have q257 := (Tropic.Step.sign_zero _ q24 (Tropic.Op.maxY q5 q21 q23) q256 :);
                                                  (Tropic.Step.cmp_link _ _ _ _ q88 q75 q257 :) :); have q260 := (fun (q101 : ¬Tropic.Promo q5 true q24 (q33 * q34)) => have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 51 48))) (@Tropic.Lin.ofNotPromo q5 q38 q24 _ _ _ (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) q101) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 47)))
                                                  (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q252 q253) :); have q255 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q108 _ q222) _ (Tropic.Lin.plus _ _ _ _ _ q251 _ q254) :);
                                                  (Tropic.Lin.finish q5 q38 true q24 true (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 42))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 43)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 43)) (Tropic.Pack.spot (Nat.pow 51 37))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 44)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 45)) (Tropic.Pack.spot (Nat.pow 51 41))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 44))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 46)) (Tropic.Pack.spot (Nat.pow 51 45))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 51 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 47)) (Tropic.Pack.spot (Nat.pow 51 48))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 42))))))) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 37)))))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 41)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 46)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 47)))))) q255 0 (@Tropic.checked q5 q38 _ 51 rfl rfl) q258 :) :); have q261 := (Tropic.Step.promo_cmp _ _ _ _
                                                  (Classical.byContradiction q260) :); have q262 := (Tropic.Step.cmp_link _ q44 _ _ q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) :); have q263 := (Tropic.Mag.ofMul _ _ _ _
                                                  (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) rfl q262 :); have q264 := (Tropic.Mag.ofUnit _ _
                                                  (Tropic.Mag.join q5 q89 q90) _ q263 :); have q265 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q100 _ q264) :); have q279 := (Tropic.Mag.plus _ _ _ _
                                                  (@Tropic.Mag.ofUnit q5 q38 q89 _ q263) _ (@Tropic.Mag.plus q5 q38 q89 _ (@Tropic.Mag.weak q5 q38 q89 q44 q17 _ (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) q24 _
                                                  (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75 (Tropic.Mag.twoMark q5 q89)) _ (@Tropic.Mag.weak q5 q38 q89 q44 q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) (Tropic.Mag.twoMark q5 q89))) :); have q288 := (Tropic.Mag.plus _ _ _ _ q287 _
                                                  (@Tropic.Mag.ofUnit q5 q38 _ _ q263) :); have q289 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.ofUnit q5 q38 _ _ (Tropic.Mag.negUnit _ _ _ q68)) _
                                                  (@Tropic.Mag.ofUnit q5 q38 _ _ (Tropic.Mag.negUnit _ _ _ q76))) _ q288 :); have q297 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q38 q7 _ q263) _ (@Tropic.Mag.times q5 q38 q7 _
                                                  (@Tropic.Mag.strong q5 q38 q7 q7 q8 _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 10 _ 51 rfl rfl) q9 q46) 4) :); have q300 := (fun
                                                  (q298 : Tropic.Good q5 false false q33) => Tropic.Step.cmp_link _ q44 _ _ q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) (@Tropic.Step.prod_left q5 q33 q34 _ rfl q298) :); have q304 := (fun
                                                  (q302 : Tropic.Good q5 false false q34) => Tropic.Step.cmp_link _ q44 _ _ q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) (@Tropic.Step.prod_right q5 q33 q34 _ rfl q302) :);
                                                  have q315 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q90) q30) (Scale.v q6.r)) q36) _ q263 :);
                                                  have q318 := (Tropic.Mag.plus _ _ _ _ q315 _ (Tropic.Mag.times _ _ _ _ q317 4) :); have q376 := (fun (q283 : Tropic.Cmp q5 q44 q33 q13) => have q301 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) q283 q300 (Tropic.Mag.twoMark q5 q7) :); have q310 := (fun (q296 : Tropic.Cmp q5 q44 q34 q15) =>
                                                  have q305 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) q296 q304 (Tropic.Mag.twoMark q5 q7) :);
                                                  have q306 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 q7 _ q137 _ (@Tropic.Mag.weak q5 q38 q7 q44 q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) (Tropic.Mag.twoMark q5 q7))) _ (Tropic.Mag.plus _ _ _ _ q301 _ q305) :);
                                                  have q307 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q81 _ q297) _ q306 :); have q308 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 q7 _
                                                  (Tropic.Mag.plus _ _ _ _ q40 _ q133) _ (@Tropic.Mag.plus q5 q38 q7 _ q47 _ (@Tropic.Mag.plus q5 q38 q7 _ q69 _ q77))) _ q307 :); have q309 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (@Tropic.spot_intro q5 q38 0 _ 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 1 q12 51 rfl rfl) q41 q11 _ q308 (@Tropic.checked q5 q38 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q309 :) :);
                                                  have q311 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) q310 :); have q312 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q34 _ q274)
                                                  (Tropic.Pack.spot (Nat.pow 51 6)) q311 :); have q355 := (fun (q313 : Tropic.Cmp q5 q44 q34 q35) => have q322 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) (mod_rd z) (Tropic.Step.cmp_link _ _ _ _ q313 q304) q321 :); have q335 := (Tropic.Mag.plus _ _ _ _ q318 _ (Tropic.Mag.plus _ _ _ _ q322 _ q334) :);
                                                  have q336 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.weak q5 q38 _ q44 q17 _ (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) q24 _
                                                  (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75 q333) _ (@Tropic.Mag.weak q5 q38 _ q44 q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) q333)) _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.weak q5 q38 _ q44 q33 _
                                                  (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) q283 q300 q333) _ (@Tropic.Mag.weak q5 q38 _ q44 q34 _
                                                  (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) q35 _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) q313 q304 q333)) :); have q337 := (Tropic.Mag.plus _ _ _ _ q314 _
                                                  (Tropic.Mag.plus _ _ _ _ q335 _ q336) :); have q338 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q38 0 _ 51 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q38 1 q12 51 rfl rfl) q41 q11 _ q337 (@Tropic.checked q5 q38 _ 51 rfl rfl) :); have q344 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q338 q340) q343 :);
                                                  have q354 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q344 q349) q353 :); (Tropic.Mag.finish _ _ q354 :) :); have q356 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                  (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) q355 :); have q360 := (fun (q295 : ¬Tropic.Cmp q5 q44 q34 q37) => have q357 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                  (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) q295 :); have q358 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 51)) q356 (Tropic.Pack.spot (Nat.pow 51 57)) q357 :);
                                                  (Tropic.Lin.finish q5 q38 false q34 false (Tropic.Pack.spot (Nat.pow 51 50)) (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 56)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 50)))))
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 57)) (Tropic.Pack.spot (Nat.pow 51 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56))))))
                                                  (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 51)) (Tropic.Pack.spot (Nat.pow 51 57)))) (Tropic.Lin.plus _ _ _ _ _ q312 _ q358) 0
                                                  (@Tropic.checked q5 q38 _ 51 rfl rfl) q304 :) :); have q363 := (fun (q294 : Tropic.Good q5 true false q37) => have q361 := (Tropic.Step.sign_zero _ _ q294 (@Iff.mp _ _
                                                  (@Tropic.Op.leSub q5 _ q35) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q360) q304 q361 :) :); have q365 := (fun (q290 : ¬Tropic.Cmp q5 q44 q37 q35) =>
                                                  have q291 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) q290 :); have q292 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 56)) q268
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 51))) q291 :); have q293 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q38 _ q37 _ (@Tropic.Lin.radd q5 q38 q37 _
                                                  (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) q35 _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) _ _ q267 (@Tropic.Op.subRow q5 _ q35))) _ q292 :); (Tropic.Lin.finish q5 q38 true q37 false
                                                  (Tropic.Pack.spot (Nat.pow 51 57)) (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 57)) (Tropic.Pack.spot
                                                  (Nat.pow 51 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 56)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 51))))) q293 0
                                                  (@Tropic.checked q5 q38 _ 51 rfl rfl) q363 :) :); have q366 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q360) q304 :); have q367 := (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q365) q366 :); have q368 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl)
                                                  (mod_rd z) q367 q321 :); have q369 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q38 _ _ (@Tropic.Mag.strong q5 q38 _ q7 q8 _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 10 _ 51 rfl rfl) q9 q46) 4) _ q368 :); have q370 := (Tropic.Mag.plus _ _ _ _ q369 _ (@Tropic.Mag.plus q5 q38 _ _ q334 _ (@Tropic.Mag.weak q5 q38 _ q44 q17 _
                                                  (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75 q333)) :); have q371 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 _ _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) q333) _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q33 _ (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) q13 _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) q283 q300 q333)) _ (@Tropic.Mag.plus q5 q38 _ _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q34 _ (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) q37 _ (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) (Classical.byContradiction q360) q304 q333) _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q37 _ (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) q35 _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) (Classical.byContradiction q365) q366 q333)) :);
                                                  have q372 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q286 _ q289) _ (Tropic.Mag.plus _ _ _ _ q370 _ q371) :); have q373 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (@Tropic.spot_intro q5 q38 0 _ 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 1 q12 51 rfl rfl) q41 q11 _ q372 (@Tropic.checked q5 q38 _ 51 rfl rfl) :); have q374 := (Tropic.Mag.joinOut _ _ _ _
                                                  (Tropic.Mag.joinOut _ _ _ _ q373 q340) q343 :); have q375 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q374 q349) q353 :); (Tropic.Mag.finish _ _ q375 :) :);
                                                  have q377 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q38 3 q13 51 rfl rfl) q376 :); have q378 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 3))) q377 2 :); have q383 := (fun (q280 : ¬Tropic.Cmp q5 q44 q33 (Slot.t s)) => have q379 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q128 q280 :);
                                                  have q380 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))) q379 2 :); have q381 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q33 _ q282) _
                                                  (Tropic.Lin.plus _ _ _ _ _ q378 _ q380) :); (Tropic.Lin.finish q5 q38 false q33 true (Tropic.Pack.spot (Nat.pow 51 49)) (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 51 3)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 51 25)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 49)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 51 25)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 24))) 2))) q381 0 (@Tropic.checked q5 q38 _ 51 rfl rfl) q300 :) :); have q384 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) _ _ q128
                                                  (Classical.byContradiction q383) q300 (Tropic.Mag.twoMark q5 q89) :); have q390 := (fun (q275 : Tropic.Cmp q5 q44 q34 q15) => have q385 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) q275 q304 (Tropic.Mag.twoMark q5 q89) :); have q386 := (Tropic.Mag.plus _ _ _ _ q177 _
                                                  (Tropic.Mag.plus _ _ _ _ q384 _ q385) :); have q387 := (Tropic.Mag.plus _ _ _ _ q278 _ (Tropic.Mag.plus _ _ _ _ q279 _ q386) :); have q388 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) q1 q46 _ q387 (@Tropic.checked q5 q38 _ 51 rfl rfl) :); have q389 := (Tropic.Mag.joinOut _ _ _ _
                                                  (Tropic.Mag.joinOut _ _ _ _ q388 q188) q195 :); (Tropic.Mag.finish _ _ q389 :) :); have q391 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) q390 :);
                                                  have q392 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q34 _ q274) (Tropic.Pack.spot (Nat.pow 51 6)) q391 :); have q409 := (fun (q393 : Tropic.Cmp q5 q44 q34 q35) =>
                                                  have q394 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q38 _ q90 q35 _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) q8 _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) (mod_rd z)
                                                  (@Tropic.Step.cmp_link q5 q44 q34 q35 q393 q304) (@Tropic.Mag.rightMark q5 _ q89 q90 (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.weak q5 q38 _ q44 q8 _
                                                  (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) q15 _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) (Classical.byContradiction q332) q46 q99) _ (@Tropic.Mag.weak q5 q38 _ q44 q17 _
                                                  (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75 q99)) :); have q395 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q38 _ _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) q99) _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 _ _ q128 _ _ q97 q173 q176 q99)) _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.weak q5 q38 _ q44 q33 _ (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) _ _ q128
                                                  (Classical.byContradiction q383) q300 q99) _ (@Tropic.Mag.weak q5 q38 _ q44 q34 _ (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) q35 _
                                                  (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) q393 q304 q99)) :); have q396 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q265) _ (Tropic.Mag.plus _ _ _ _ q394 _ q395) :);
                                                  have q397 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) q1 q46 _ q396
                                                  (@Tropic.checked q5 q38 _ 51 rfl rfl) :); have q406 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q397 q401) q405 :); (Tropic.Mag.finish _ _
                                                  (Tropic.Mag.joinOut _ _ _ _ q406 q407) :) :); have q410 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) q409 :); have q414 := (fun
                                                  (q273 : ¬Tropic.Cmp q5 q44 q34 q37) => have q411 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) q273 :); have q412 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.spot (Nat.pow 51 51)) q410 (Tropic.Pack.spot (Nat.pow 51 57)) q411 :); (Tropic.Lin.finish q5 q38 false q34 false (Tropic.Pack.spot (Nat.pow 51 50))
                                                  (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 56))
                                                  (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 50))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 57))
                                                  (Tropic.Pack.spot (Nat.pow 51 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56)))))) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 51))
                                                  (Tropic.Pack.spot (Nat.pow 51 57)))) (Tropic.Lin.plus _ _ _ _ _ q392 _ q412) 0 (@Tropic.checked q5 q38 _ 51 rfl rfl) q304 :) :); have q417 := (fun (q272 : Tropic.Good q5 true false q37) =>
                                                  have q415 := (Tropic.Step.sign_zero _ _ q272 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q35) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q414) q304 q415 :) :);
                                                  have q419 := (fun (q266 : ¬Tropic.Cmp q5 q44 q37 q35) => have q269 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) q266 :);
                                                  have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 56)) q268 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 51))) q269 :); have q271 := (Tropic.Lin.plus _ _ _ _ _
                                                  (@Tropic.Lin.ofZero q5 q38 _ q37 _ (@Tropic.Lin.radd q5 q38 q37 _ (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) q35 _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 56 _ 51 rfl rfl) (@Tropic.Op.subRow q5 _ q35))) _ q270 :); (Tropic.Lin.finish q5 q38 true q37 false (Tropic.Pack.spot (Nat.pow 51 57))
                                                  (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 57)) (Tropic.Pack.spot (Nat.pow 51 51))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 51 56)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 56)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 51))))) q271 0
                                                  (@Tropic.checked q5 q38 _ 51 rfl rfl) q417 :) :); have q420 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q414) q304 :); have q421 := (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q419) q420 :); have q422 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl)
                                                  (mod_rd z) q421 (@Tropic.Mag.rightMark q5 _ q89 q90 (@Tropic.Mag.rootMark q5 _)) :); have q423 := (Tropic.Mag.plus _ _ _ _ q422 _ (@Tropic.Mag.weak q5 q38 _ q44 q8 _
                                                  (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) q15 _ (Tropic.spot_intro q5 q38 6 q15 51 rfl rfl) (Classical.byContradiction q332) q46 q99) :); have q424 := (Tropic.Mag.plus _ _ _ _ q423 _
                                                  (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.weak q5 q38 _ q44 q17 _ (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q88 q75 q99) _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q24 _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q5 q38 48 _ 51 rfl rfl) q261 (Tropic.Step.cmp_link _ _ _ _ q88 q75) q99)) :);
                                                  have q425 := (Tropic.Mag.plus _ _ _ _ q424 _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.plus q5 q38 _ _ (@Tropic.Mag.weak q5 q38 _ q44 _ _ q128 _ _ q97 q173 q176 q99) _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q33 _ (Tropic.spot_intro q5 q38 49 q33 51 rfl rfl) _ _ q128 (Classical.byContradiction q383) q300 q99)) _ (@Tropic.Mag.plus q5 q38 _ _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q34 _ (Tropic.spot_intro q5 q38 50 q34 51 rfl rfl) q37 _ (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) (Classical.byContradiction q414) q304 q99) _
                                                  (@Tropic.Mag.weak q5 q38 _ q44 q37 _ (Tropic.spot_intro q5 q38 57 q37 51 rfl rfl) q35 _ (Tropic.spot_intro q5 q38 51 q35 51 rfl rfl) (Classical.byContradiction q419) q420 q99))) :);
                                                  have q426 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q265) _ q425 :); have q427 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 5 _ 51 rfl rfl) q1 q46 _ q426 (@Tropic.checked q5 q38 _ 51 rfl rfl) :); have q428 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q427 q401) q405 :);
                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q428 q407) :) :); have q431 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q38 14 q24 51 rfl rfl) q430 :);
                                                  have q441 := (fun (q437 : Tropic.Good q5 true true q17) => Tropic.Step.prod_nz _ q16 _ _ (Tropic.Op.divRow q5 q16 q12) q67 q74 (Tropic.Step.sign_zero _ _ q439 q437) :); have q443 := (fun
                                                  (q82 : ¬Tropic.Cmp q5 q44 q17 q18) => have q432 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q38 9 q18 51 rfl rfl) q82 :); have q435 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))) q432 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18))) q434 :); have q436 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 51 14))) q431 _ q435 :); (Tropic.Lin.finish q5 q38 true q17 true (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))))))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18)))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q436) 0 (@Tropic.checked q5 q38 _ 51 rfl rfl) q441 :) :);
                                                  have q444 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q38 8 q17 51 rfl rfl) _ _ (Tropic.spot_intro q5 q38 9 q18 51 rfl rfl) (Classical.byContradiction q443) q75
                                                  (Tropic.Mag.twoMark q5 q7) :); have q445 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q38 q7 _ (@Tropic.Mag.strong q5 q38 q7 q7 q8 _ (Tropic.spot_intro q5 q38 2 q8 51 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q38 10 _ 51 rfl rfl) q9 q46) 4) _ q444 :); have q446 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q80) _ (Tropic.Mag.plus _ _ _ _ q81 _ q445) :);
                                                  have q449 := (Tropic.Mag.forceOut _ _ _ _ _ _ q447 _ _ (Tropic.spot_intro q5 q38 1 q12 51 rfl rfl) q41 q11 _ (Tropic.Mag.plus _ _ _ _ q71 _ q446) q448 :); (Tropic.Mag.finish _ _ q449 :)
                                                exact Classical.byContradiction q450)

end Params

namespace Plates
open Params Classical
variable {plain : Bool} (z : Plates plain) [FlightPage z]

theorem sub_toll {s p m n}
    (h : z.toll s p + z.fare p n.shift ≤ z.fare p m.shift) :
    z.Sub s p m n := by
  rw [toll, ← fare_add, ← fare_add, fare_mono] at h
  have e := (z.sub_ratio s p).twist (z.sepBill s p)
  have f := (e.trans (z.sub_sep s p)).twist n.shift
  refine Sub.trans (z.sub_shape ?_ ?_ s p)
    (Sub.trans f (z.sub_shape (by simp; exact n.shape_min) (by simp) s p))
  · simp; exact m.shape_max
  · simpa

theorem sub_gapBill (s p) (m n : Mode) :
    z.Sub s p (m.twist (z.gapBill s p m n)) n := by
  apply sub_toll
  rw [Mode.shift_twist, fare_add, add_comm (z.fare p m.shift), ← sub_le_iff_le_add]
  exact (z.gapBill_fare ..).2.1

end Plates
end OAI.NumberTheory.RankCircuits.Square
