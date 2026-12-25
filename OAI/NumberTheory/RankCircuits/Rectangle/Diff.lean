-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace NF
variable (k : NF)

theorem diff_nonneg (p) : 0 ≤ k.diff p := by
  (suffices q0 : ∀ (x3 : StationField), ∀ (x4 : Nat.Primes), @LE.le ℝ _ 0 (@diffLog x3.K _ (diff._proof_1 ⟨⟨PUnit.unit, x3⟩, x4⟩) x4) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q19 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q17 := (fun
        (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun
        (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (diff._proof_2 k p) _ q8 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (diff k p) _ (fun i => diffLog (q2 i).K (q4 i)) q6 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q13 := (fun
        (q12 : ShelfModel.Sample) => q0 (q2 q12) (q4 q12) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q11 q13) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q15 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q17 :)
      exact Transfer.doneClose _ _ q19); clear k diff_nonneg p; intro k p); exact diffLog_nonneg _ _

theorem diff_zero {p} (h : ¬ k.Ram p) : k.diff p = 0 := by
  (suffices q0 : ∀ {x4 : Nat.Primes}, ∀ (x5 : StationField), (@Not (@Dvd.dvd ℤ _ (Nat.cast x4.val) (@NumberField.discr x5.K _ (Ram._proof_1 ⟨⟨PUnit.unit, x4⟩, x5⟩)))) → @Eq ℝ (@diffLog x5.K _ (diff._proof_1
     ⟨⟨PUnit.unit, x5⟩, x4⟩) x4) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Nat.cast ρ.1.2.val ∣ NumberField.discr ρ.2.K) _ _ q7 :); have q15 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), ¬Nat.cast (q2 (q9.run i)).val ∣ NumberField.discr (q4
        (q9.run i)).K) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (diff._proof_2 k p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ k q4 q5 q9)) (@Rep.reidx q1 _ _ p q2 q3 q9)) :); have q12 := (Transfer.tr_eq _ _ (diff k p) _ _ _ q11 (@Transfer.tr_std q9.stage ℝ 0) :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 _
        (q10 q13)) :); (Transfer.doneBase q9.stage _ q14 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (Ram k p) _ q8) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q19 :)
      exact Transfer.doneClose _ _ q21); clear k diff_zero p h; intro p k h); exact Unram.diffLog_eq h

end NF

namespace Params
variable (z : Params)

theorem sum_diff : hsumOn z.primes (fun p => z.k.diff p) = z.k.rd := by
  have h := z.fits.ram
  (suffices q0 : ∀ (capture : StationField), ∀ (x4 : Finset Nat.Primes), (∀ (p : Nat.Primes), (@Dvd.dvd ℤ _ (Nat.cast p.val) (@NumberField.discr capture.K _ (NF.Ram._proof_1 ⟨⟨PUnit.unit, p⟩, capture⟩))) → p ∈ x4) → @Eq ℝ
     (@FMeasure.eval Nat.Primes (FMeasure.count x4) (fun (p : Nat.Primes) => @diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, p⟩) p)) (@rdLog capture.K _ (NF.kits._proof_1 ⟨PUnit.unit, capture⟩)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      let q22 := HMeasure.count z.primes
      let q23 := HFinset.pred (HMeasure.supp q22)
      let q24 := opackOn q23 fun p => NF.diff q4 p
      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q46 := (fun (q5 : ShelfModel.Sample → Finset Nat.Primes) (q6 : Rep q1 z.primes q5) => have q18 := (fun
        (q7 : HPrime) (q8 : Reidx q1) (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q7 _ q9 (@Transfer.Prog.models_empty q8.stage) q10 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q8.run i)) q11 (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Nat.cast ρ.1.2.val ∣ NumberField.discr ρ.2.K) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q8.stage)
        (@Transfer.tr_std q8.stage Type Nat.Primes) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ z.primes _ (fun i => q5 (q8.run i)) q14 (Rep.reidx q6 q8) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ q7 _ q9 q15 q10 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :); (Transfer.tr_arrow (NF.Ram q4 q7) _ _ _ q13 q17 :) :);
        have q19 := (@Transfer.tr_all q1 hPrimes (fun i => Nat.Primes) (fun p => NF.Ram q4 p → Settings.Has z.toSettings p) (fun i p => Nat.cast p.val ∣ NumberField.discr (q2 i).K → p ∈ q5 i) (@Transfer.tr_std q1 Type Nat.Primes) q18 :);
        have q45 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample) (p : Nat.Primes), Nat.cast p.val ∣ NumberField.discr (q2 (q20.run i)).K → p ∈ q5 (q20.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type Nat.Primes) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMeasure.count._proof_1 hPrimes z.primes) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q25 (@Rep.reidx q1 _ _ _ q5 q6 q20)) :); have q27 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
        (HMeasure hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q22 (fun i => ⟨PUnit.unit, Nat.Primes⟩) (fun i => FMeasure.count (q5 (q20.run i))) q25 q26 :); have q35 := (fun
        (q28 : Obj.El hPrimes) (q29 : Reidx q20.stage) (q30 : ShelfModel.Sample → Nat.Primes) (q31 : Rep q29.stage q28 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2
        (q20.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q3 q20) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q28 _ q30 q32 q31 :); (Transfer.Prog.rep_read _ _ _ _ _
        (NF.diff._proof_2 q4 q28) _ q33 :) :); have q36 := (opackOn_rep _ _ (fun p => NF.diff q4 p) _ _ (fun i p => diffLog (q2 (q20.run i)).K p) (@Transfer.tr_std q20.stage Type Nat.Primes) (@Transfer.tr_std q20.stage Type ℝ) q35 q23 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr hPrimes (fixed ℝ)) _ q24 _ (fun i p => diffLog (q2 (q20.run i)).K p) q27 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMeasure.eval._proof_1 hPrimes q22 q24) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q20.run i)) (@Transfer.Prog.models_empty q20.stage)
        (Rep.reidx q3 q20) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.rd._proof_1 q4) _ q39 :); have q41 := (Transfer.tr_eq _ _ (hsumOn z.primes fun p => NF.diff q4 p) (NF.rd q4) _ _ q38 q40 :); have q43 := (fun
        (q42 : ShelfModel.Sample) => q0 _ _ (q21 q42) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.dischargeProof _ _ _ h _ q19 q45 :) :); (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q48 :)
      exact Transfer.doneClose _ _ q50); clear h; intro capture capture h)

  rw [FMeasure.eval_count]
  exact (rdLog_sum _ (fun p hp hr => hp (h p hr))).symm

theorem diff_le (p) : z.k.diff p ≤ z.k.rd := by
  by_cases h : z.k.Ram p
  · have hp := z.fits.ram p h
    rw [← sum_diff]
    (suffices q0 : ∀ (capture : Finset Nat.Primes), ∀ (x6 : Nat.Primes), (x6 ∈ capture) → ∀ (x8 : StationField), @LE.le ℝ _ (@diffLog x8.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, x8⟩, x6⟩) x6) (@FMeasure.eval Nat.Primes (FMeasure.count capture)
       (fun (x9 : Nat.Primes) => @diffLog x8.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, x8⟩, x9⟩) x9)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q16 := HMeasure.count z.primes
        let q17 := HFinset.pred (HMeasure.supp q16)
        let q18 := opackOn q17 fun p => NF.diff z.k p
        have q45 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1)
          (@Transfer.tr_std q1 Type Nat.Primes) :); have q43 := (fun (q2 : ShelfModel.Sample → Finset Nat.Primes) (q3 : Rep q1 z.primes q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
          (HFinset hPrimes) _ z.primes _ q2 q6 q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q4 q7 q5 :);
          have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q8 :); have q40 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q4 (q10.run i) ∈ q2 (q10.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type Nat.Primes) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HMeasure.count._proof_1 hPrimes z.primes) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q19 (@Rep.reidx q1 _ _ _ q2 q3 q10)) :); have q21 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
          (HMeasure hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q16 (fun i => ⟨PUnit.unit, Nat.Primes⟩) (fun i => FMeasure.count (q2 (q10.run i))) q19 q20 :);
          have q38 := (fun (q12 : ShelfModel.Sample → StationField) (q13 : Rep q10.stage z.k q12) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 z.k p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q12 (@Transfer.Prog.models_empty q10.stage) q13) (@Rep.reidx q1 _ _ p q4 q5 q10)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.diff z.k p) _
          (fun i => diffLog (q12 i).K (q4 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q29 := (fun (q22 : Obj.El hPrimes) (q23 : Reidx q10.stage) (q24 : ShelfModel.Sample → Nat.Primes) (q25 : Rep q23.stage q22 q24) =>
          have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q12 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q13 q23) :); have q27 := (Transfer.Prog.models_push _
          (fun ρ => Nat.Primes) hPrimes _ q22 _ q24 q26 q25 :); (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 z.k q22) _ q27 :) :); have q30 := (opackOn_rep _ _ (fun p => NF.diff z.k p) _ _ (fun i p => diffLog (q12 i).K p)
          (@Transfer.tr_std q10.stage Type Nat.Primes) (@Transfer.tr_std q10.stage Type ℝ) q29 q17 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr hPrimes (fixed ℝ)) _ q18 _ (fun i p => diffLog
          (q12 i).K p) q21 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 hPrimes q16 q18) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsumOn z.primes fun p =>
          NF.diff z.k p) _ (fun i => (FMeasure.count (q2 (q10.run i))).eval fun p => diffLog (q12 i).K p) q15 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) =>
          q0 _ _ (q11 q35) (q12 q35) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) StationField) q38 :) :);
          (Transfer.dischargeProof _ _ _ hp _ q9 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q41 :) :);
          (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) q43 :)
        exact Transfer.doneClose _ _ q45); clear p h hp; intro capture p hp capture)
    rw [FMeasure.eval_count]
    exact Finset.single_le_sum (fun p _ => diffLog_nonneg _ p) hp
  · rw [z.k.diff_zero h]; exact z.k.rd_nonneg

theorem mod_rd : z.u.Mod z.k.rd := z.fits.rd

theorem mod_diff (p) : z.u.Mod (z.k.diff p) := by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := NF.diff z.k p
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Tropic.Step.one q4
                                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                   have q7 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => NF.rd z.k) fun h => Tropic.Op.sub q4 q2
                                                     (NF.rd z.k)) }) 2 (NF.rd z.k) 7 rfl rfl
                                                   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => NF.rd z.k) fun h => Tropic.Op.sub q4 q2
                                                     (NF.rd z.k)) }) 3 (Tropic.Op.sub q4 q2 (NF.rd z.k)) 7 rfl rfl
                                                   have q11 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 (NF.rd z.k))) (Tropic.Op.leSub q4 q2 (NF.rd z.k)) (diff_le z p)
                                                   let q16 := Scale.v z.u
                                                   have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => NF.rd z.k) fun h => Tropic.Op.sub q4 q2
                                                     (NF.rd z.k)) }) 0 q5 7 rfl rfl
                                                   have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => NF.rd z.k) fun h => Tropic.Op.sub q4 q2
                                                     (NF.rd z.k)) }) 1 q2 7 rfl rfl
                                                   have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => NF.rd z.k) fun h => Tropic.Op.sub q4 q2
                                                     (NF.rd z.k)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 7 1)))))) 7 rfl rfl
                                                   have q27 := fun (q1 : ¬Scale.Mod z.u q2) => have q17 := (fun (q14 : Tropic.Good q4 true true q2) => have q15 := (Tropic.Step.sign_zero q4 q2 (NF.diff_nonneg z.k p) q14 :);
                                                     (Tropic.Step.cmp_z q4 q16 q2 q5 q1 q15 :) :); have q19 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q2 (NF.rd z.k)) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 q11) :);
                                                     have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q2 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q2 _
                                                     (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q4 q2 _))) _ q12 :); (Tropic.Lin.finish q4
                                                     ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => NF.rd z.k) fun h => Tropic.Op.sub q4 q2 (NF.rd z.k)) }) true q2 true
                                                     (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                                                     (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 7 3))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q4 q16 q2 q5 q1) :);
                                                     have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q21 (mod_rd z) q20 (Tropic.Mag.rootMark q4 q16) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q4 _ q16 _ q2 _
                                                     (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ _ q9 (Classical.byContradiction q19) (Tropic.Step.cmp_z q4 q16 q2 q5 q1) (@Tropic.Mag.twoMark q4 q16)) :);
                                                     have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q24 q1 q7 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                   exact Classical.byContradiction q27)

theorem sum_res_diff :
    Scale.sumOn z.primes (fun p => z.G.res (z.k.diff p)) = z.G.res z.k.rd := by
  rw [Scale.sumOn_res _ (g := fun p => z.k.diff p) (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℝ) (fun ρ => diffLog ρ.1.2.K ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J) ‹Plot x›)) (
                                                               fun _ _ => by (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1 _
                                                                              let q2 := z.toSettings
                                                                              let q3 := NF.diff z.k qi1
                                                                              have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                              let q7 := Tropic.Step.one q6
                                                                              have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                              have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                              let q11 := Tropic.Step.two q6
                                                                              let q12 := Scale.v q2.G
                                                                              have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                    NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3 (NF.rd z.k)))) }) 2
                                                                                (NF.rd z.k) 7 rfl rfl
                                                                              have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                    NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3 (NF.rd z.k)))) }) 8
                                                                                (Tropic.Op.sub q6 q3 (NF.rd z.k)) 7 rfl rfl
                                                                              have q15 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (NF.rd z.k))) (Tropic.Op.leSub q6 q3 (NF.rd z.k)) (diff_le z qi1)
                                                                              have q24 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 (Scale.v q2.u)) (Scale.v q2.r)) (Scale.v q2.h))
                                                                              have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
                                                                              have q26 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                    NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3
                                                                                (NF.rd z.k)))) }) 0 q7 7 rfl rfl
                                                                              have q29 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                    NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3
                                                                                (NF.rd z.k)))) }) 1 q3 7 rfl rfl
                                                                              have q30 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                 NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3 (NF.rd z.k)))) })
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                              have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                                              have q34 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                    NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3 (NF.rd z.k)))) }) 4
                                                                                (Scale.v q2.h) 7 rfl rfl
                                                                              have q35 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                    NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3 (NF.rd z.k)))) }) 5
                                                                                (Tropic.Step.cost q6 (Scale.v q2.h)) 7 rfl rfl
                                                                              have q36 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 (Scale.v q2.u)) (Scale.v q2.r)) (Scale.v q2.h))
                                                                              have q37 := Tropic.Mag.weak _ _ _ q11 _ _ q34 _ _ q35 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q33) q36
                                                                              have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q24)) _ q37
                                                                              have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q26)) _ q38
                                                                              have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                (@And.right _ _ q4))) q9 _ q39 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                                              have q41 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q12 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                                              have q42 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                    NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3
                                                                                (NF.rd z.k)))) }) 6 q12 7 rfl rfl
                                                                              have q43 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                                                    NF.rd z.k) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                                (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3 (NF.rd z.k)))) }) 7
                                                                                (Tropic.Step.cost q6 q12) 7 rfl rfl
                                                                              have q44 := Tropic.Mag.weak _ _ _ q11 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q41) q36
                                                                              have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q12 _ (@Tropic.spot_intro q6 _ 7 _ 7 rfl rfl) (@Tropic.Mag.leftMark q6 _ q12 _ q25)) _ q44
                                                                              have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q26)) _ q45
                                                                              have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q6 _ 6 q12 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                (@And.right _ _ q4))) q9 _ q46 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                                              have q49 := fun (q1 : ¬Scale.Mod q2.G q3) => have q20 := (fun (q18 : Tropic.Good q6 true true q3) => have q19 := (Tropic.Step.sign_zero q6 q3
                                                                                (NF.diff_nonneg z.k qi1) q18 :); (Tropic.Step.cmp_z q6 q12 q3 q7 q1 q19 :) :); have q22 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 (NF.rd z.k)) =>
                                                                                have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 7 8))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q14 q15) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _
                                                                                (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 8 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl)
                                                                                (@Tropic.Op.subRow q6 q3 _))) _ q16 :); (Tropic.Lin.finish q6
                                                                                ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd z.k) fun h => q2.bar))
                                                                                     (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7
                                                                                (fun h => Tropic.Step.cost q6 q12) fun h => Tropic.Op.sub q6 q3 (NF.rd z.k)))) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 8)) (Tropic.Pack.spot
                                                                                (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 7 8))))) q17 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                                                                (Classical.byContradiction q22) (Tropic.Step.cmp_z q6 q12 q3 q7 q1) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q26 (mod_rd z) q23
                                                                                (Tropic.Mag.rightMark _ _ _ _ q25) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q6 _ _ q11 q3 _
                                                                                (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ _ q13 (Classical.byContradiction q22) (Tropic.Step.cmp_z q6 q12 q3 q7 q1) (@Tropic.Mag.twoMark q6 _)) :);
                                                                                have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q29 q1 q9 _ q28 q30 :); have q32 := (Tropic.Mag.joinOut _ _ _ _ q31
                                                                                (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q26 _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _
                                                                                (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q7 _ q26 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _
                                                                                (Tropic.Mag.leftMark _ _ _ _ q24))) (@Tropic.checked q6 _ _ 7 rfl rfl)) :); have q48 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q40) q47 :);
                                                                                (Tropic.Mag.finish _ _ q48 :)
                                                                              exact Classical.byContradiction q49)), sum_diff]

end Params
end OAI.NumberTheory.RankCircuits.Square
