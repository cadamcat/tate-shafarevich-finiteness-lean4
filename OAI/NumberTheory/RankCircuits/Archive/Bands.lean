-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Igneous.Giant
public import OAI.NumberTheory.EllipticRank.ScaleEj
public import OAI.NumberTheory.RankCircuits.Igneous.Job
public import OAI.NumberTheory.RankCircuits.Square.Station

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square

inductive Camp | main
  deriving DecidableEq

namespace Camp

abbrev rank (_ : Camp) := Q
abbrev rankN (_ : Camp) := QN
abbrev rankS (_ : Camp) := QS

variable (s : Camp)

/-- Test-prime ceiling. -/
abbrev roof := s.rank 100000000
abbrev u := s.rankS 200000000
abbrev r := s.rankS 300000000
abbrev h := s.rankS 400000000
abbrev G (_ : Camp) := SlackS 600000000
abbrev sharp (_ : Camp) := EjS 54
abbrev T : ℕˢ := s.rankN 700000000
abbrev n : ℕˢ := s.rankN 1000000000


def primes (s : Camp) : HFinset hPrimes :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => Finset (Subtype Nat.Prime)) (fun ρ => Finset.subtype Nat.Prime (Finset.range (⌊(delta% ρ.2)⌋₊ + 1))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty
    (Q 100000000)) (HFinset hPrimes) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Q 100000000) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Q 100000000) _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset (Subtype Nat.Prime)) (fun ρ => Finset.subtype Nat.Prime (Finset.range (⌊ρ.2⌋₊ + 1))) _ (HFinset hPrimes) _ q4
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) :); (Transfer.doneBase q1 _ q5 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
       exact Transfer.doneClose _ _ q8))

theorem mem_primes (p : HPrime) : p ∈ s.primes ↔ p.num ≤ s.roof := by
  have h : 0 ≤ s.roof := by cases s; (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Q 100000000
                                      have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.sign_cover _ _ q2)
                                      have q8 := fun (q1 : ¬0 ≤ roof main) => q1 (Classical.byContradiction q7)
                                      exact Classical.byContradiction q8)
  unfold primes
  (suffices q0 : ∀ (capture : ℝ), (0 ≤ capture) → ∀ (x6 : Nat.Primes), @Iff (@Membership.mem Nat.Primes (Finset Nat.Primes) _ (Finset.subtype Nat.Prime (Finset.range (⌊capture⌋₊ + 1))) x6) (Nat.cast x6.val ≤ capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := Q 100000000
      let q17 := HFinset hPrimes
      have q21 := fun (q13 : ShelfModel.Stage) => have q19 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q13 q4 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q14 (@Transfer.Prog.models_empty q13) q15 :);
        have q18 := (Transfer.Prog.fits _ (fun ρ => Finset (Subtype Nat.Prime)) (fun ρ => Finset.subtype Nat.Prime (Finset.range (⌊ρ.2⌋₊ + 1))) _ q17 _ q16 (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13) (@Transfer.tr_std q13 Type _))) :); (Transfer.doneBase q13 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℝ) q19 :)
      let q24 := Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty q4
      have q25 := Transfer.doneClose _ _ q21
      have q29 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have q44 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q42 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (roof s) _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q41 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q8.stage)
        (@Transfer.tr_std q8.stage Type Nat.Primes) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q17 _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => Finset
        (Subtype Nat.Prime)) (fun ρ => Finset.subtype Nat.Prime (Finset.range (⌊ρ.2⌋₊ + 1))) q24 q17 q25) _ (fun i => Finset.subtype Nat.Prime (Finset.range (⌊q2 (q8.run i)⌋₊ + 1))) q12 q23 :); have q39 := (fun
        (q10 : ShelfModel.Sample → Nat.Primes) (q11 : Rep q8.stage p q10) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q10 q26 q11 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q27 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q10 (@Transfer.Prog.models_empty q8.stage) q11 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q10 i).val) (@Transfer.Prog.models_empty q8.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (HPrime.num p) _ (fun i => Nat.cast (q10 i).val) (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q32) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (roof s) _ (fun i => q2
        (q8.run i)) q33 (Rep.reidx q3 q8) :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 _ (q9 q36) (q10 q36) :); have q38 := (Transfer.finish _ _
        (Transfer.tr_iff _ _ _ _ q28 q35) q37 :); (Transfer.doneBase q8.stage _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type Nat.Primes) q39 :) :); (Transfer.dischargeProof _ _ _ h _ q7 q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q42 :)
      exact Transfer.doneClose _ _ q44); clear p h; intro capture h p)
  unfold Nat.Primes at *
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff h]

instance : s.u.Light s.primes := by
  constructor
  have h : 0 ≤ s.roof := by cases s; (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Q 100000000
                                      have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.sign_cover _ _ q2)
                                      have q8 := fun (q1 : ¬0 ≤ roof main) => q1 (Classical.byContradiction q7)
                                      exact Classical.byContradiction q8)
  have p : 0 ≤ (HFinset.card s.primes : ℝˢ) ∧
      (HFinset.card s.primes : ℝˢ) ≤ s.roof + 1 := by
    unfold primes
    (suffices q0 : ∀ (capture : ℝ), (0 ≤ capture) → @And (@LE.le ℝ _ 0 (@Nat.cast ℝ _ (@Finset.card Nat.Primes (Finset.subtype Nat.Prime (Finset.range (⌊capture⌋₊ + 1)))))) (@LE.le ℝ _ (@Nat.cast ℝ _ (@Finset.card Nat.Primes
       (Finset.subtype Nat.Prime (Finset.range (⌊capture⌋₊ + 1))))) (capture + 1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := Q 100000000
        let q11 := Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty q4
        let q12 := HFinset hPrimes
        have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q13 q4 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q14
          (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => Finset (Subtype Nat.Prime)) (fun ρ => Finset.subtype Nat.Prime (Finset.range (⌊ρ.2⌋₊ + 1))) _ q12 _ q16 (@Transfer.Prog.rep_readType q13 _ _ _ _
          (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13) (@Transfer.tr_std q13 Type _))) :); (Transfer.doneBase q13 _ q17 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℝ) q18 :)
        have q21 := Transfer.doneClose _ _ q20
        let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => Finset (Subtype Nat.Prime)) (fun ρ => Finset.subtype Nat.Prime (Finset.range (⌊ρ.2⌋₊ + 1))) q11 q12 q21
        let q23 := HFinset.card q22
        have q40 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q38 := (fun
          (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (roof s) _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :);
          have q37 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage)
          (@Transfer.tr_std q8.stage ℝ 0) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q8.stage)
          (@Transfer.tr_std q8.stage Type Nat.Primes) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q12 _ q22 _ (fun i => Finset.subtype Nat.Prime (Finset.range (⌊q2 (q8.run i)⌋₊ + 1))) q24
          (@Transfer.Prog.rep_read _ _ _ _ q11 q12 q21 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ q4 q2 q3 q8))) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 hPrimes q22) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => Finset.card (Finset.subtype Nat.Prime (Finset.range (⌊q2 (q8.run i)⌋₊ + 1))))
          (@Transfer.Prog.models_empty q8.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q23) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q23) _
          (fun i => Nat.cast (Finset.card (Finset.subtype Nat.Prime (Finset.range (⌊q2 (q8.run i)⌋₊ + 1))))) q10 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (roof s) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ q4 q2 q3 q8)) (@Transfer.tr_std _ ℝ _)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q23) _ (fun i => Nat.cast (Finset.card
          (Finset.subtype Nat.Prime (Finset.range (⌊q2 (q8.run i)⌋₊ + 1))))) (@Transfer.Prog.models_empty q8.stage) q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (roof s + 1) _ (fun i => q2
          (q8.run i) + 1) q32 q31 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q36 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q30 q34) (fun (q35 : ShelfModel.Sample) => q0 _ (q9 q35)) :);
          (Transfer.doneBase q8.stage _ q36 :) :); (Transfer.dischargeProof _ _ _ h _ q7 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q38 :)
        exact Transfer.doneClose _ _ q40); clear h; intro capture h)
    constructor
    · positivity
    unfold Nat.Primes
    rw [Finset.card_subtype]
    refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans ?_
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    gcongr; exact Nat.floor_le h
  cases s; (set_option backward.isDefEq.respectTransparency false in
            let q2 : (Hy ℝ) := hnatCast (HFinset.card (primes main))
            have q3 := @Nat.le_of_ble_eq_true (Nat.succ 100000000) 200000000 rfl
            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
            let q6 := Q 100000000
            let q7 := Tropic.Step.one q5
            have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 200000000) q7) (@Iff.refl _) (Q_gap q3)
            have q9 := Tropic.Step.cmp_link q5 (Scale.v (u main)) (Q 200000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
            have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h =>
              Q 200000000) (Tropic.fork q5 5 (fun h => roof main + 1) fun h => Tropic.Op.sub q5 q2 (roof main + 1))) }) 0 q7 11 rfl rfl
            have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v (u main)) q6) _ (Tropic.Mag.ofOne _ _ _ q10)
            have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h =>
              Q 200000000) (Tropic.fork q5 5 (fun h => roof main + 1) fun h => Tropic.Op.sub q5 q2 (roof main + 1))) }) 2 (Tropic.Step.cost q5 q6) 11 rfl rfl
            have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v (u main)) q6)
            have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
            have q17 := fun (q15 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q15)
            let q18 := Tropic.Step.two q5
            have q19 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h =>
              Q 200000000) (Tropic.fork q5 5 (fun h => roof main + 1) fun h => Tropic.Op.sub q5 q2 (roof main + 1))) }) 3 q6 11 rfl rfl
            have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v (u main)) q6)
            have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q12 (Tropic.Step.cost_lb q5 q6) q17 q20
            have q23 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ q19 q7 _ q10 _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 _ _ _
              (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
            have q28 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h =>
              Q 200000000) (Tropic.fork q5 5 (fun h => roof main + 1) fun h => Tropic.Op.sub q5 q2 (roof main + 1))) }) 6 (Tropic.Op.sub q5 q2 (roof main + 1)) 11 rfl rfl
            have q29 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (roof main + 1))) (Tropic.Op.leSub q5 q2 (roof main + 1)) (@And.right _ _ p)
            have q39 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h =>
              Q 200000000) (Tropic.fork q5 5 (fun h => roof main + 1) fun h => Tropic.Op.sub q5 q2 (roof main + 1))) }) 1 q2 11 rfl rfl
            have q40 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h =>
              Q 200000000) (Tropic.fork q5 5 (fun h => roof main + 1) fun h => Tropic.Op.sub q5 q2 (roof main + 1))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
            have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q7 _ q10 (@And.right _ _ (@QS_cmp _))
              (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 _ _ q6 q13)) (@Tropic.checked q5 _ _ 11 rfl rfl)
            have q44 := fun (q1 : ¬Scale.Mod (u main) q2) => have q26 := (fun (q24 : Tropic.Cmp q5 q18 q2 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ _ _ q7 _ q10 q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) q1 q9 _
              (@Tropic.Mag.weak q5 _ _ q18 q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) q7 _ q10 q24 (@Tropic.Step.cmp_z q5 _ q2 q7 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 11 rfl rfl)) :);
              have q27 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q26) :); have q34 := (fun (q31 : Tropic.Good q5 true true q2) =>
              have q32 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card (primes main))) q31 :); (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1 q32 :) :); have q36 := (fun (q22 : ¬Tropic.Cmp q5 q18 q2 q6) =>
              have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
              (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q28 q29) :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4
              (Tropic.fork q5 3 (fun h => q6) fun h => Q 200000000) (Tropic.fork q5 5 (fun h => roof main + 1) fun h => Tropic.Op.sub q5 q2 (roof main + 1))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1))
              (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0
              (@Tropic.checked q5 _ _ 11 rfl rfl) q34 :) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q19 (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v
              (u main)) q2 q7 q1) q20 :); have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _ (Tropic.Mag.plus _ _ _ _ q21 _ q37) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q39 q1 q9 _ q38 q40 :);
              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q42) :)
            exact Classical.byContradiction q44)

theorem standard_mem (p : Nat.Primes) : std p ∈ s.primes := by
  rw [s.mem_primes]
  have h : HPrime.num (std p) = std (p.val : ℝ) := by (suffices q0 : Eq (α := ℝ) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat (std p))
                                                          have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                          have q3 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes p
                                                          have q4 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) q2 q3
                                                          have q5 := Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 (std p)) _ q4
                                                          have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat (std p)) _ (fun i => p.val) q2 q5
                                                          have q7 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast p.val)
                                                          have q8 := Transfer.tr_eq _ _ (HPrime.num (std p)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q6) q7
                                                          exact Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0))); rfl
  rw [h]; cases s; (set_option backward.isDefEq.respectTransparency false in
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                    let q8 := Q 100000000
                    have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => std (Nat.cast p.val)) fun h => Tropic.Op.sub q4 (std
                      (Nat.cast p.val)) q8) }) 3 (Tropic.Op.sub q4 (std (Nat.cast p.val)) q8) 7 rfl rfl
                    have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => std (Nat.cast p.val)) fun h => Tropic.Op.sub q4 (std
                      (Nat.cast p.val)) q8) }) 1 q8 7 rfl rfl
                    have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => std (Nat.cast p.val)) fun h => Tropic.Op.sub q4 (std
                      (Nat.cast p.val)) q8) }) 2 (std (Nat.cast p.val)) 7 rfl rfl
                    have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 (std (Nat.cast p.val)) q8)
                    have q13 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q12)
                    have q24 := fun (q22 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q8 true q22)
                    let q25 := Tropic.Step.two q4
                    have q26 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => std (Nat.cast p.val)) fun h => Tropic.Op.sub q4 (std
                      (Nat.cast p.val)) q8) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                    have q29 := @Iff.mp _ (¬Tropic.Cmp q4 q25 q8 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                    have q30 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => std (Nat.cast p.val)) fun h => Tropic.Op.sub q4 (std
                      (Nat.cast p.val)) q8) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                    have q32 := fun (q1 : ¬std (Nat.cast p.val) ≤ roof main) => have q16 := (fun (q14 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (std (Nat.cast p.val)) q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q8)
                      (@Tropic.Step.sign_cover q4 _ q14)) :); have q17 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q9 (Classical.byContradiction q16) :); have q20 := (fun (q7 : ¬Tropic.Promo q4 true q8 (std (Nat.cast p.val))) =>
                      have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (@Tropic.Lin.ofNotPromo q4 _ q8 _ _ _ q11 q7) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q4
                      ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => std (Nat.cast p.val)) fun h => Tropic.Op.sub q4 (std (Nat.cast p.val)) q8) }) true q8 true
                      (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0
                      (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q8) (@And.left _ _ (@Q_large _))) :) :); have q21 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q20) :);
                      have q27 := (Tropic.Mag.weak _ _ _ q25 _ _ q11 _ _ q26 (And.left (trop_std (Nat.cast p.val))) (Tropic.Step.cmp_link _ q25 _ _ q21 q24) (Tropic.Mag.rootMark q4 q25) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
                      (@Tropic.Mag.weak q4 _ q25 q25 q8 _ q10 _ _ q11 q21 q24 (Tropic.Mag.rootMark q4 q25)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q10 q29 q6 _ q28 q30 :); (Tropic.Mag.finish _ _ q31 :)
                    exact Classical.byContradiction q32)

/-- Settings at a camp for arbitrary lane set. -/
abbrev settings (E : EC.Env) (L : Obj.{0}) [HFinite L] [Nonempty L] : Settings where
  G := s.G
  sharp := s.sharp
  sharp_ge := by cases s; (set_option backward.isDefEq.respectTransparency false in
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           let q5 := Slack 600000000
                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                             (Tropic.Step.of_zero q4 q5 true q2)
                           have q8 := Tropic.Step.cmp_link q4 (Scale.v (G main)) q5 (Tropic.Step.one q4) (@And.right _ _ (@SlackS_cmp _)) q7
                           let q9 := Slack 0
                           let q10 := Q 510000000
                           have q11 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 0 (Tropic.Step.one q4) 15 rfl rfl
                           have q12 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 1 (Scale.v (G main)) 15 rfl rfl
                           have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (sharp main)) q5)
                           have q16 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                              (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h =>
                             q10) fun h => Tropic.Op.sub q4 q9 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                           have q18 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                           have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 54) (Tropic.Step.one q4)) (@Iff.refl _) q18
                           have q20 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ q11 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.leftMark q4 _ _ q5 q14)
                           have q22 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 6 (Tropic.Op.sub q4 (Ej 0) q10) 15 rfl rfl
                           have q23 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 7 q10 15 rfl rfl
                           have q24 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 5 (Ej 0) 15 rfl rfl
                           have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 (Tropic.Op.subRow q4 (Ej 0) q10)
                           have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 15 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q4 _ 2 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q10)
                           have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                           have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl)
                             (@Tropic.Op.subRow q4 _ _)) _ q27
                           have q29 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 3 (Ej 54) 15 rfl rfl
                           have q31 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 4 (Tropic.Op.sub q4 (Ej 0) (Ej 54)) 15 rfl rfl
                           have q32 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 54))) (Tropic.Op.leSub q4 (Ej 0) (Ej 54)) (@And.left _ _ (@Ej_trigger _))
                           have q33 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q10)) (Tropic.Op.eqSub q4 (Ej 0) q10) (And.left (And.right (Ej_trigger 0)))
                           have q34 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 (Tropic.Step.of_zero _ _ false q33)
                           have q35 := And.right (And.right (And.right (Slack_growth 0)))
                           have q36 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q9 q10)) (Tropic.Op.eqSub q4 q9 q10) q35
                           have q37 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 8 (Tropic.Op.sub q4 q9 q10) 15 rfl rfl
                           have q38 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 (Tropic.Step.of_zero _ _ true q36)
                           have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q38
                           have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q31 q32) _ q39
                           have q42 := fun (q21 : ¬Tropic.Promo q4 true q9 (Ej 54)) => have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q21) :); (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main))
                                                                                                        (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h =>
                                                                                Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) true q9 true
                                                                                (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 15 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q40) 0
                                                                                (@Tropic.checked q4 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (Slack_growth 0))) :)
                           have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                           have q44 := @Nat.le_of_ble_eq_true (Nat.succ 0) 600000000 rfl
                           have q45 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q9 (Tropic.Step.one q4)) (@Iff.refl _) (Slack_gap q44)
                           have q46 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                                 (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7
                             (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 2 q9 15 rfl rfl
                           have q47 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v (sharp main)) q5)
                           have q48 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q46 _ _ q29 q43 (Tropic.Step.cmp_z _ _ _ _ q45) q47
                           have q49 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (G main)) (Tropic.fork q4 2 (fun h => q9) fun h => Ej 54))
                                                              (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 54)) fun h => Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h =>
                             q10) fun h => Tropic.Op.sub q4 q9 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                           have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q46 q45 q8 _ (Tropic.Mag.plus _ _ _ _ q20 _ q48) q49
                           have q52 := fun (q1 : ¬G main ≤ sharp main) => have q13 := (Tropic.Step.cmp_z q4 (Scale.v (sharp main)) (Scale.v (G main)) (Tropic.Step.one q4) q1 :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11 (And.left
                             (SlackS_cmp 600000000)) q13 (Tropic.Mag.rightMark _ _ _ _ q14) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q12 q1 q8 _ q15 q16 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q50) :)
                           exact Classical.byContradiction q52)
  h := s.h
  r := s.r
  bar := s.r.v
  u := s.u
  gaps := by cases s; (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Scale.v (u main)
                       let q3 := Scale.v (r main)
                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                       let q7 := Tropic.Step.two q6
                       let q8 := Tropic.Step.cost q6 (Scale.v ⊥)
                       let q9 := Tropic.Step.one q6
                       let q11 := Tropic.Step.cost q6 q2
                       let q13 := Slack 600000000
                       let q14 := Tropic.Step.zero q6
                       have q16 := fun (q12 : Tropic.Good q6 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q14 q13) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q13 true q12)
                       let q17 := Scale.v (G main)
                       have q18 := Tropic.Step.cmp_link q6 q17 q13 q9 (@And.right _ _ (@SlackS_cmp _)) q16
                       let q20 := Q 200000000
                       have q22 := fun (q19 : Tropic.Good q6 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q6 true true q20) (Tropic.Op.ltNot q6 q14 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q20 true q19)
                       let q23 := Tropic.Step.cost q6 q3
                       have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q25 := Scale.v (h main)
                       let q26 := Tropic.Step.cost q6 q25
                       let q27 := Tropic.Step.cost q6 q17
                       let q28 := Q 509999999
                       let q29 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q9) (Tropic.fork q6 2 (fun h => Scale.v ⊥) (Tropic.fork q6 3 (fun h =>
                                                          q11) fun h => q2))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q23) (Tropic.fork q6 6 (fun h => q3) fun h => Q 300000000)) (Tropic.fork q6 8 (fun h => q20) (Tropic.fork q6 9
                                                          (fun h => 2) fun h => Tropic.Op.sub q6 2 q2)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => Tropic.Op.sub q6 2 q3) (Tropic.fork q6 12 (fun h => q26) fun h =>
                         q25)) (Tropic.fork q6 14 (fun h => Q 400000000) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 2 q25) fun h => q27))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => q17) (Tropic.fork q6 18 (fun h => q13) fun h =>
                         q28)) (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q28) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 2 q17) fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2)))) }
                       have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl)
                       have q31 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q30)
                       have q34 := fun (q32 : Tropic.Good q6 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q32)
                       have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q20 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                       have q39 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
                       have q41 := fun (q10 : Tropic.Cmp q6 q7 q11 q9) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q10 q34
                         (Tropic.Mag.rootMark q6 q7) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q31 _ q35) (@Tropic.checked q6 q29 _ 11 rfl rfl) :);
                         have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 8 q20 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (And.right (QS_cmp 200000000)) q22 q36 :);
                         have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 8 q20 11 rfl rfl) q38 q18 _ q37 q39 :); (Tropic.Mag.finish _ _ q40 :)
                       have q44 := Tropic.spot_intro q6 q29 7 (Q 300000000) 11 rfl rfl
                       have q45 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
                       have q46 := @Iff.mp _ (¬Tropic.Cmp q6 q20 (Q 300000000) q9) (@Iff.refl _) (Q_gap q45)
                       have q47 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q30)
                       have q49 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.rscale q6 q29 _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) 1 2
                         (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 11 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q29 6 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl)
                         (@Tropic.Op.subRow q6 _ q3)))
                       have q51 := Tropic.spot_intro q6 q29 11 (Tropic.Op.sub q6 2 q3) 11 rfl rfl
                       have q52 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q3)) (Tropic.Op.leSub q6 2 q3) (Scale.two_le (QS 300000000))
                       have q55 := fun (q48 : ¬Tropic.Promo q6 true q9 q3) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 6 q3 11 rfl rfl) q48 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 6))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q51 q52) :);
                         (Tropic.Lin.finish q6 q29 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 6)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))))
                            (Tropic.Lin.plus _ _ _ _ _ q49 _ q53) 1 (@Tropic.checked q6 q29 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                       have q56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55)
                       have q57 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 4 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q41) q34 (Tropic.Mag.twoMark q6 q20)
                       have q59 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.rscale q6 q29 _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) 1 2
                         (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 10 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q6 q29 4 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl)
                         (@Tropic.Op.subRow q6 _ q2)))
                       have q61 := Tropic.spot_intro q6 q29 10 (Tropic.Op.sub q6 2 q2) 11 rfl rfl
                       have q62 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q2)) (Tropic.Op.leSub q6 2 q2) (Scale.two_le (QS 200000000))
                       have q65 := fun (q58 : ¬Tropic.Promo q6 true q9 q2) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 4 q2 11 rfl rfl) q58 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 4))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q61 q62) :);
                         (Tropic.Lin.finish q6 q29 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 4)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))))
                            (Tropic.Lin.plus _ _ _ _ _ q59 _ q63) 1 (@Tropic.checked q6 q29 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                       have q66 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65)
                       have q67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.left _ _ (QS_cmp 200000000)) (Tropic.Step.cmp_link _ q7 _ _ q66 q18)
                         (Tropic.Mag.rootMark q6 q20)
                       have q68 := Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q57 _ q67)
                       have q69 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q11 11 rfl rfl) _ q68 (@Tropic.checked q6 q29 _ 11 rfl rfl)
                       have q74 := fun (q72 : Tropic.Good q6 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q72)
                       have q79 := fun (q71 : Tropic.Cmp q6 q7 q23 q9) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 5 q23 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q71 q74
                         (Tropic.Mag.twoMark q6 q20) :); have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 5 q23 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q75) (@Tropic.checked q6 q29 _ 11 rfl rfl) :);
                         have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q46) q76 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ q44 q46 q18 _ q77 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :)
                       have q80 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 5 q23 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 6 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q79) q74 (Tropic.Mag.twoMark q6 q20)
                       have q84 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) 11 rfl rfl
                       have q86 := fun (q43 : Tropic.Cmp q6 q2 q3 q9) => have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 6 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q43
                         (Tropic.Step.cmp_link _ q7 _ _ q56 q18) q69 :); have q81 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q70 _ q80) :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _
                         (Tropic.spot_intro q6 q29 5 q23 11 rfl rfl) _ q81 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                         (Tropic.Step.cmp_z _ _ _ _ q46) q82 :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ q44 q46 q18 _ q83 q84 :); (Tropic.Mag.finish _ _ q85 :)
                       have q87 := @Iff.mpr _ (¬Tropic.Cmp q6 q2 q3 q9) (Iff.refl (¬Grow q2 q3 1)) q86
                       have q89 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q29 5 q23 11 rfl rfl) (Tropic.Mag.rootMark q6 q3)
                       have q90 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 6 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 5 q23 11 rfl rfl) (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_link _ q7 _ _ q56 q18)
                         (Tropic.Mag.twoMark q6 q3)
                       have q91 := Tropic.Mag.ofUnit _ _ q3 _ q30
                       have q92 := Tropic.Mag.plus _ _ _ _ q89 _ q90
                       have q94 := fun (q88 : ¬Tropic.Cmp q6 q3 q3 q9) => have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 6 q3 11 rfl rfl) q88 q18 _
                         (Tropic.Mag.plus _ _ _ _ q91 _ q92) (@Tropic.checked q6 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :)
                       have q96 := Tropic.spot_intro q6 q29 14 (Q 400000000) 11 rfl rfl
                       have q97 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                       have q98 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q9) (@Iff.refl _) (Q_gap q97)
                       have q99 := Tropic.Mag.ofUnit _ _ (Q 300000000) _ (Tropic.Mag.negUnit _ _ _ q30)
                       have q101 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.rscale q6 q29 _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) 1 2
                         (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 15 _ 11 rfl rfl) q25 _ (Tropic.spot_intro q6 q29 13 q25 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl)
                         (@Tropic.Op.subRow q6 _ q25)))
                       have q103 := Tropic.spot_intro q6 q29 15 (Tropic.Op.sub q6 2 q25) 11 rfl rfl
                       have q104 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q25)) (Tropic.Op.leSub q6 2 q25) (Scale.two_le (QS 400000000))
                       have q107 := fun (q100 : ¬Tropic.Promo q6 true q9 q25) => have q102 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 13 q25 11 rfl rfl) q100 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 13))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q103 q104) :);
                         (Tropic.Lin.finish q6 q29 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 13)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))))
                            (Tropic.Lin.plus _ _ _ _ _ q101 _ q105) 1 (@Tropic.checked q6 q29 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                       have q108 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q107)
                       have q109 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 5 q23 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 6 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q79) q74 (Tropic.Mag.twoMark q6 (Q 300000000))
                       have q110 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 6 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q7 _ _ q56 q18)
                         (Tropic.Mag.rootMark q6 (Q 300000000))
                       have q111 := Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.plus _ _ _ _ q109 _ q110)
                       have q112 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 5 q23 11 rfl rfl) _ q111 (@Tropic.checked q6 q29 _ 11 rfl rfl)
                       have q117 := fun (q115 : Tropic.Good q6 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q115)
                       have q122 := fun (q114 : Tropic.Cmp q6 q7 q26 q9) => have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 12 q26 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q114 q117
                         (Tropic.Mag.twoMark q6 (Q 300000000)) :); have q119 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 12 q26 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q99 _ q118) (@Tropic.checked q6 q29 _ 11 rfl rfl) :);
                         have q120 := (Tropic.Mag.weak _ _ _ _ _ _ q96 _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q98) q119 :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ q96 q98 q18 _ q120 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :)
                       have q123 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 12 q26 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 13 q25 11 rfl rfl) (Tropic.Step.cost_ub _ _ q122) q117 (Tropic.Mag.twoMark q6 (Q 300000000))
                       have q127 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))))) 11 rfl rfl
                       have q129 := fun (q95 : Tropic.Cmp q6 q3 q25 q9) => have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 13 q25 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q95
                         (Tropic.Step.cmp_link _ q7 _ _ q108 q18) q112 :); have q124 := (Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.plus _ _ _ _ q113 _ q123) :); have q125 := (Tropic.Mag.forceMark _ _ _ _ _
                         (Tropic.spot_intro q6 q29 12 q26 11 rfl rfl) _ q124 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ q96 _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                         (Tropic.Step.cmp_z _ _ _ _ q98) q125 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ q96 q98 q18 _ q126 q127 :); (Tropic.Mag.finish _ _ q128 :)
                       have q130 := @Iff.mpr _ (¬Tropic.Cmp q6 q3 q25 q9) (Iff.refl (¬Grow q3 q25 1)) q129
                       have q132 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q13 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                       have q134 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.rscale q6 q29 _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) 1 2
                         (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 21 _ 11 rfl rfl) q17 _ (Tropic.spot_intro q6 q29 17 q17 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl)
                         (@Tropic.Op.subRow q6 _ q17)))
                       have q136 := Tropic.spot_intro q6 q29 21 (Tropic.Op.sub q6 2 q17) 11 rfl rfl
                       have q137 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q17)) (Tropic.Op.leSub q6 2 q17) (Scale.two_le (SlackS 600000000))
                       have q140 := fun (q133 : ¬Tropic.Promo q6 true q9 q17) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 17 q17 11 rfl rfl) q133 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 17))) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 21))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q136 q137) :);
                         (Tropic.Lin.finish q6 q29 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 21)) (Tropic.Pack.spot (Nat.pow 11 17)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 21)))))
                            (Tropic.Lin.plus _ _ _ _ _ q134 _ q138) 1 (@Tropic.checked q6 q29 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                       have q141 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q140)
                       have q142 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q29 _ q7 q26 _ (Tropic.spot_intro q6 q29 12 q26 11 rfl rfl) q25 _ (Tropic.spot_intro q6 q29 13 q25 11 rfl rfl) (Tropic.Step.cost_ub _ _ q122) q117
                         (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q29 _ _ q25 _ (Tropic.spot_intro q6 q29 13 q25 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                         (Tropic.Step.cmp_link _ q7 _ _ q108 q18) (@Tropic.Mag.rightMark q6 _ q28 _ (@Tropic.Mag.rootMark q6 _)))
                       have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (Tropic.Mag.negUnit _ _ _ q30)) _ q142
                       have q144 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 12 q26 11 rfl rfl) _ q143 (@Tropic.checked q6 q29 _ 11 rfl rfl)
                       have q147 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q30)
                       have q150 := fun (q148 : Tropic.Good q6 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q148)
                       have q155 := fun (q146 : Tropic.Cmp q6 q7 q27 q9) => have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 16 q27 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q146 q150
                         (Tropic.Mag.twoMark q6 q28) :); have q152 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 16 q27 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q147 _ q151) (@Tropic.checked q6 q29 _ 11 rfl rfl) :);
                         have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 18 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q16 q152 :);
                         have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 18 q13 11 rfl rfl) q132 q18 _ q153 (@Tropic.checked q6 q29 _ 11 rfl rfl) :);
                         (Tropic.Mag.finish _ _ q154 :)
                       have q156 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q28 (Q 400000000))
                       have q157 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 16 q27 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 17 q17 11 rfl rfl) (Tropic.Step.cost_ub _ _ q155) q150 q156
                       have q162 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 509999999 rfl
                       have q163 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q28 q9) (@Iff.refl _) (Q_gap q162)
                       have q164 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 19 q28 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 20 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q28) (Tropic.Step.cmp_z _ _ _ _ q163) q156
                       have q165 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q29 _ q28 _ (@Tropic.spot_intro q6 q29 20 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ q28 _ (@Tropic.Mag.rootMark q6 _))) _ q164
                       have q166 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ q30) _ q165
                       have q167 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 19))))))) 11 rfl rfl
                       have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 19 q28 11 rfl rfl) q163 q18 _ q166 q167
                       have q170 := fun (q131 : Tropic.Cmp q6 q25 q17 q9) => have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 17 q17 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q131
                         (Tropic.Step.cmp_link _ q7 _ _ q141 q18) q144 :); have q158 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (Tropic.Mag.negUnit _ _ _ q30)) _ (Tropic.Mag.plus _ _ _ _ q145 _ q157) :);
                         have q159 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 16 q27 11 rfl rfl) _ q158 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q6 q29 18 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q16 q159 :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 18 q13 11 rfl rfl) q132 q18 _ q160 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q168) :)
                       have q171 := @Iff.mpr _ (¬Tropic.Cmp q6 q25 q17 q9) (Iff.refl (¬Grow q25 q17 1)) q170
                       have q172 := @And.intro (r main < h main) (h main < G main) q130 q171
                       have q173 := @And.intro (Scale.Mod (r main) q3) _ (Classical.byContradiction q94) q172
                       have q174 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q55)
                       have q175 := @Iff.mpr (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q14 q3) q174
                       have q176 := @And.intro (Much q2 1 q3) _ q87 (And.intro q175 q173)
                       have q181 := fun (q179 : Tropic.Good q6 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q179)
                       have q185 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q29 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 4 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q41) q34 (Tropic.Mag.rootMark q6 q7)
                       have q192 := Tropic.spot_intro q6 q29 2 (Scale.v ⊥) 11 rfl rfl
                       have q195 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.rscale q6 q29 _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) 1 2
                         (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 22 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 9 _ 11 rfl rfl) _ _ q192 (@Tropic.Op.subRow q6 _ _))
                       have q198 := Tropic.spot_intro q6 q29 22 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 11 rfl rfl
                       have q199 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                       have q200 := Tropic.Lin.ofGood _ _ _ (Scale.v ⊥) _ _ _ q198 q199
                       have q204 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q29 9 2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                       have q205 := Tropic.Lin.rzPlus _ _ _ q204 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ q198 _ _ (Tropic.spot_intro q6 q29 9 2 11 rfl rfl) _ _ q192 (@Tropic.Op.subRow q6 _ _)))
                       have q206 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                       have q210 := fun (q203 : ¬Tropic.Promo q6 true q9 (Scale.v ⊥)) => have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q192 q203)
                         (Tropic.Pack.spot (Nat.pow 11 22)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q198 q206) :); have q208 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q205) _ q207 :);
                         (Tropic.Lin.finish q6 q29 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 22)) (Tropic.Pack.spot
                            (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 22)))) q208 1
                            (@Tropic.checked q6 q29 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                       have q211 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q210)
                       have q213 := fun (q194 : ¬Tropic.Cmp q6 q7 (Scale.v ⊥) q9) => have q196 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q194 :); have q197 := (Tropic.Lin.times _ _ _ _
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q196 2 :); have q201 := (Tropic.Lin.plus _ _ _ _ _ q197 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 22))) q200 :); have q202 := (Tropic.Lin.plus _ _ _ _ _
                         (Tropic.Lin.ofZero _ _ true (Scale.v ⊥) _ q195) _ q201 :); (Tropic.Lin.finish q6 q29 true (Scale.v ⊥) true (Tropic.Pack.spot (Nat.pow 11 2)) q192 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 22)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 11 22))))) q202 0 (@Tropic.checked q6 q29 _ 11 rfl rfl) q211 :)
                       have q214 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q210)
                       have q215 := Tropic.Mag.weak _ _ _ _ _ _ q192 _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (Classical.byContradiction q213) (Tropic.Step.cmp_link _ q7 _ _ q214 q18) (Tropic.Mag.rootMark q6 q7)
                       have q221 := fun (q1 : ¬(⊥ < u main ∧ Much q2 1 q3 ∧ 0 < q3 ∧ Scale.Mod (r main) q3 ∧ r main < h main ∧ h main < G main)) => have q178 := (fun (q42 : ¬Tropic.Cmp q6 (Scale.v ⊥) q2 q9) => have q177 := (@And.intro
                         (⊥ < u main) _ (@Iff.mpr _ _ (@Iff.refl _) q42) q176 :); (q1 q177 :) :); have q191 := (fun (q4 : Tropic.Cmp q6 q7 q8 q9) => have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q8 11 rfl rfl) _ _
                         (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) q4 q181 (Tropic.Mag.rootMark q6 q7) :); have q183 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q8 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q31 _ q182)
                         (@Tropic.checked q6 q29 _ 11 rfl rfl) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q9 11 rfl rfl) (Classical.byContradiction q178)
                         (Tropic.Step.cmp_link _ q7 _ _ q66 q18) q183 :); have q186 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q184 _ q185) :); have q187 := (Tropic.Mag.forceMark _ _ _ _ _
                         (Tropic.spot_intro q6 q29 3 q11 11 rfl rfl) _ q186 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); have q188 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q11 11 rfl rfl) q187 :);
                         have q189 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q30) _ q188 :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q9 11 rfl rfl) _ _
                         (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) q41 q18 _ q189 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q190 :) :); have q193 := (Tropic.Mag.weak _ _ _ q7 _ _
                         (Tropic.spot_intro q6 q29 0 q8 11 rfl rfl) _ _ q192 (Tropic.Step.cost_ub _ _ q191) q181 (Tropic.Mag.rootMark q6 q7) :); have q216 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q193 _ q215) :);
                         have q217 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q8 11 rfl rfl) _ q216 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); have q218 := (Tropic.Mag.marked _ _ _ _ _
                         (Tropic.spot_intro q6 q29 0 q8 11 rfl rfl) q217 :); have q219 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q30) _ q218 :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) q191 q18 _ q219 (@Tropic.checked q6 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q220 :)
                       exact Classical.byContradiction q221)
  n := s.n
  T := s.T
  bounds := by cases s; (set_option backward.isDefEq.respectTransparency false in
                         let q2 := Scale.v (sharp main)
                         let q3 : (Hy ℝ) := hnatCast (T main)
                         let q4 := q3 ^ 4
                         let q5 : (Hy ℝ) := hnatCast (n main)
                         have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 54 rfl)
                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                         let q9 := Tropic.Step.one q8
                         have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 54) q9) (@Iff.refl _) q6
                         have q11 := Tropic.Step.cmp_link q8 q2 (Ej 54) q9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                         let q13 := Tropic.Step.two q8
                         let q14 := Q 700000000
                         let q15 := Q 1000000000
                         let q16 := Tropic.Step.cost q8 q2
                         have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q18 : (Tropic.Basis q8) := { base := 33, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q15) (Tropic.fork q8 2 (fun h => q3) fun h => q4)) (Tropic.fork q8 5
                                                            (Tropic.fork q8 4 (fun h => q5) fun h => Tropic.Step.cost q8 q14) (Tropic.fork q8 6 (fun h => q14) fun h => Tropic.Op.sub q8 q3 q14))) (Tropic.fork q8 11 (Tropic.fork q8 9
                           (Tropic.fork q8 8 (fun h => q16) fun h => q2) (Tropic.fork q8 10 (fun h => Q 510000001) fun h => Tropic.Step.cost q8 (Q 510000001))) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Ej 54) fun h => 2)
                           (Tropic.fork q8 14 (fun h => Tropic.Op.sub q8 2 q2) fun h => Tropic.Op.sub q8 q5 q15))) }
                         have q19 := Tropic.spot_intro q8 q18 7 (Tropic.Op.sub q8 q3 q14) 33 rfl rfl
                         have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q18 6 q14 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q3 33 rfl rfl) (Tropic.Op.subRow q8 q3 q14)
                         have q21 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzNeg _ _ _ q20)
                         have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 q14) (@QN_cast _))
                         have q26 := fun (q12 : ¬Tropic.Cmp q8 q13 q14 q3) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 2 q3 33 rfl rfl) q12 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 2))) q22 (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q19 q23) :);
                           (Tropic.Lin.finish q8 q18 true q14 true (Tropic.Pack.spot (Nat.pow 33 6)) (@Tropic.spot_intro q8 _ 6 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.spot
                              (Nat.pow 33 7)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q8 q18 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q14) (@And.left _ _ (@Q_large _))) :)
                         have q27 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
                         have q28 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 510000001) q14 q9) (@Iff.refl _) (Q_gap q27)
                         have q29 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q28)
                         have q30 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q18 2 q3 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 3 q4 33 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q4) q29
                         have q31 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 q14 q2) _ q30
                         have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl)
                         have q36 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q35)
                         have q39 := fun (q37 : Tropic.Good q8 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                         have q44 := fun (q34 : Tropic.Cmp q8 q13 q16 q9) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 8 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) q34 q39 (Tropic.Mag.twoMark q8
                           (Ej 0)) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q18 8 q16 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40) (@Tropic.checked q8 q18 _ 33 rfl rfl) :);
                           have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 12 (Ej 54) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q41 :);
                           have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 12 (Ej 54) 33 rfl rfl) q10 q11 _ q42 (@Tropic.checked q8 q18 _ 33 rfl rfl) :);
                           (Tropic.Mag.finish _ _ q43 :)
                         have q45 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Q 510000001) (Ej 54))
                         have q46 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q8 q18 8 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 9 q2 33 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q39 q45
                         have q48 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.rscale q8 q18 _ _ (@Tropic.spot_intro q8 q18 13 _ 33 rfl rfl) q9 _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) 1 2
                           (@Tropic.Op.castRow q8 2)) _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 14 _ 33 rfl rfl) q2 _ (Tropic.spot_intro q8 q18 9 q2 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 13 _ 33 rfl rfl)
                           (@Tropic.Op.subRow q8 _ q2)))
                         have q50 := Tropic.spot_intro q8 q18 14 (Tropic.Op.sub q8 2 q2) 33 rfl rfl
                         have q51 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 q2)) (Tropic.Op.leSub q8 2 q2) (Scale.two_le (EjS 54))
                         have q54 := fun (q47 : ¬Tropic.Promo q8 true q9 q2) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 9 q2 33 rfl rfl) q47 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 9))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q50 q51) :);
                           (Tropic.Lin.finish q8 q18 true q9 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 33 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 9)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
                              (Tropic.Lin.plus _ _ _ _ _ q48 _ q52) 1 (@Tropic.checked q8 q18 _ 33 rfl rfl) (Tropic.Step.pos_one q8) :)
                         have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                         have q56 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Q 510000001) (Ej 54))
                         have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 9 q2 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) (And.left (EjS_cmp 54)) (Tropic.Step.cmp_link _ q13 _ _ q55 q11)
                           (Tropic.Mag.rightMark _ _ _ _ q56)
                         have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ (@Tropic.Mag.negUnit q8 q18 _ (@Tropic.Mag.ofOne q8 q18 _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q46 _ q57)
                         have q59 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q18 8 q16 33 rfl rfl) _ q58 (@Tropic.checked q8 q18 _ 33 rfl rfl)
                         have q63 := Tropic.spot_intro q8 q18 10 (Q 510000001) 33 rfl rfl
                         have q64 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 54) (Q 510000001) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
                         have q65 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                         have q66 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 510000000) (Q 510000001) q9) (@Iff.refl _) (Q_gap q65)
                         have q67 := Tropic.Mag.weak _ _ _ q13 _ _ q63 _ _ (@Tropic.spot_intro q8 q18 11 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q66) q45
                         have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q18 _ _ _ (@Tropic.spot_intro q8 q18 11 _ 33 rfl rfl) (@Tropic.Mag.leftMark q8 _ _ _ q56)) _ q67
                         have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ q35) _ q68
                         have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) _ _ q63 q64 q11 _ q69 (@Tropic.checked q8 q18 _ 33 rfl rfl)
                         have q72 := fun (q33 : Tropic.Cmp q8 q2 q3 q9) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 2 q3 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) q33 q29 q59 :);
                           have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.weak q8 q18 _ q13 q14 _ (Tropic.spot_intro q8 q18 6 q14 33 rfl rfl) q3 _ (Tropic.spot_intro q8 q18 2 q3 33 rfl rfl) (Classical.byContradiction q26)
                           (Tropic.Step.cmp_z _ _ _ _ q28) q45) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q14 33 rfl rfl) q28 q11 _ q61
                           (@Tropic.checked q8 q18 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q70) :)
                         have q73 := @Iff.mpr _ (¬Tropic.Cmp q8 q2 q3 q9) (Iff.refl (¬Grow q2 q3 1)) q72
                         have q77 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 15 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q8 q18 1 q15 33 rfl rfl) q5 _
                           (Tropic.spot_intro q8 q18 4 q5 33 rfl rfl) (@Tropic.Op.subRow q8 q5 q15)))
                         have q79 := Tropic.spot_intro q8 q18 15 (Tropic.Op.sub q8 q5 q15) 33 rfl rfl
                         have q80 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q5 q15) (@QN_cast _))
                         have q83 := fun (q76 : ¬Tropic.Cmp q8 q13 q15 q5) => have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 4 q5 33 rfl rfl) q76 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 4))) q78 (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q79 q80) :);
                           (Tropic.Lin.finish q8 q18 true q15 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q8 q18 1 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.spot
                              (Nat.pow 33 15)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q81) 0 (@Tropic.checked q8 q18 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q15) (@And.left _ _ (@Q_large _))) :)
                         have q84 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
                         have q85 := @Iff.mp _ (¬Tropic.Cmp q8 q14 q15 q9) (@Iff.refl _) (Q_gap q84)
                         have q86 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) (Tropic.Step.cmp_z _ _ _ _ q85)
                         have q89 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q8 q18 _ q14 _ (@Tropic.spot_intro q8 q18 5 _ 33 rfl rfl) (@Tropic.Mag.leftMark q8 _ q14 q2 (@Tropic.Mag.rootMark q8 _))) 4
                         have q90 := Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.times q8 q18 _ _ (@Tropic.Mag.weak q8 q18 _ q13 q14 _ (Tropic.spot_intro q8 q18 6 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 5 _ 33 rfl rfl)
                           (@Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.twoMark q8 _)) 4)
                         have q93 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 q14) (@QN_cast _))
                         have q99 := fun (q96 : Tropic.Good q8 true true q3) => have q97 := (Tropic.Step.sign_zero q8 q3 (trop_hnatCast (QN 700000000)) q96 :);
                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q28) q97 :)
                         have q101 := fun (q91 : ¬Tropic.Cmp q8 q13 q3 q14) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 6 q14 33 rfl rfl) q91 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 6))) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 q93) :); have q95 := (Tropic.Lin.plus _ _ _ _ _
                           (@Tropic.Lin.ofZero q8 q18 _ q3 _ q20) _ q94 :); (Tropic.Lin.finish q8 q18 true q3 true (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q8 q18 2 q3 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) q95 0 (@Tropic.checked q8 q18 _ 33 rfl rfl) q99 :)
                         have q102 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q14 q2)
                         have q103 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 2 q3 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 6 q14 33 rfl rfl) (Classical.byContradiction q101) q29 q102
                         have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q18 _ q13 q15 _ (Tropic.spot_intro q8 q18 1 q15 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q18 4 q5 33 rfl rfl) (Classical.byContradiction q83)
                           (Tropic.Step.cmp_z _ _ _ _ q85) (@Tropic.Mag.twoMark q8 _)) _ (Tropic.Mag.times _ _ _ _ q103 4)
                         have q106 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) 4) (Tropic.Pack.times (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 33 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4))))) 33 rfl rfl
                         have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ q35) _ (@Tropic.Mag.marked q8 q18 _ q14 _ (@Tropic.spot_intro q8 q18 5 _ 33 rfl rfl) (@Tropic.Mag.leftMark q8 _ q14 q2
                           (@Tropic.Mag.rootMark q8 _)))
                         have q109 := Tropic.Mag.plus _ _ _ _ q108 _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.weak q8 q18 _ q13 q14 _ (Tropic.spot_intro q8 q18 6 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 5 _ 33 rfl rfl)
                           (@Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q28) q102) _ q103)
                         have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q3 33 rfl rfl) q72 q11 _ q109 (@Tropic.checked q8 q18 _ 33 rfl rfl)
                         have q112 := fun (q1 : ¬(Much q2 1 q3 ∧ Much q2 q4 q5)) => have q75 := (fun (q32 : ¬Tropic.Cmp q8 q2 q5 q4) => have q74 := (@And.intro (Much q2 1 q3) (Much q2 q4 q5) q73 (@Iff.mpr _ _ (@Iff.refl _) q32) :);
                           (q1 q74 :) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 4 q5 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 3 q4 33 rfl rfl) (Classical.byContradiction q75) q86
                           (@Tropic.Mag.rightMark q8 _ q14 q2 (@Tropic.Mag.rootMark q8 _)) :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 33 rfl rfl))) _
                           (Tropic.Mag.plus _ _ _ _ q31 _ q87) :); have q105 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q90 _ q104) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q8 q18 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q15 33 rfl rfl) q85 q11 _ q105 q106 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q107 q110) :)
                         exact Classical.byContradiction q112)
  L := L
  primes := s.primes
  log_mod p hp := by
    have := (s.mem_primes p).mp hp
    cases s; (set_option backward.isDefEq.respectTransparency false in
              let q2 := HPrime.log p
              have q3 := @Nat.le_of_ble_eq_true (Nat.succ 100000000) 200000000 rfl
              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
              let q6 := Q 100000000
              let q7 := Tropic.Step.one q5
              have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 200000000) q7) (@Iff.refl _) (Q_gap q3)
              have q9 := Tropic.Step.cmp_link q5 (Scale.v (u main)) (Q 200000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
              have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              let q11 := Tropic.Op.sub q5 2 (HPrime.num p)
              let q12 := Tropic.Op.inv q5 2
              let q13 := Tropic.Op.sub q5 q2 (HPrime.num p)
              let q14 : (Tropic.Basis q5) := { base := 35, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6)
                                                 (Tropic.fork q5 4 (fun h => q11) fun h => Q 200000000))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => 2) (Tropic.fork q5 7 (fun h => q12) fun h => q13)) (Tropic.fork q5 10 (Tropic.fork q5 9
                (fun h => HPrime.num p) fun h => Tropic.Op.sub q5 (HPrime.num p) q6) (Tropic.fork q5 11 (fun h => 1 / 2) fun h => Tropic.Op.sub q5 (1 / 2) q2))) }
              have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl)
              have q16 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v (u main)) q6) _ q15
              have q17 := Tropic.spot_intro q5 q14 2 (Tropic.Step.cost q5 q6) 35 rfl rfl
              have q18 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v (u main)) q6)
              have q19 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q18)
              have q22 := fun (q20 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q20)
              let q23 := Tropic.Step.two q5
              have q24 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v (u main)) q6)
              have q25 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q14 3 q6 35 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q5 q6) q22 q24
              have q27 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
              have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) _ _ q27
              have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 6 _ 35 rfl rfl) q7 _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _
                (Tropic.Lin.rzTimes _ _ _ q28 2)
              have q30 := Tropic.spot_intro q5 q14 9 (HPrime.num p) 35 rfl rfl
              have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) (Tropic.Op.subRow q5 q2 (HPrime.num p))
              have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q11 _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q5 q14 6 _ 35 rfl rfl)
                (@Tropic.Op.subRow q5 _ _)))
              have q33 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q32)
              have q39 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                (Nat.pow 35 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) 2))) 35 rfl rfl
              have q41 := fun (q36 : ¬Tropic.Cmp q5 q23 q12 q7) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _
                (@Tropic.Lin.ofZero q5 q14 _ q12 _ (@Tropic.Lin.rzNeg q5 q14 _ q28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q37 :);
                (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 35 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) q38 1 q39 (Tropic.Op.scalePos _ _ _ _ q27) :)
              have q44 := fun (q42 : Tropic.Good q5 false false q12) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.of_zero _ _ true q42)
              have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) (Classical.byContradiction q41) q44 (Tropic.Mag.twoMark q5 (Scale.v (u main)))
              have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 10 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 3 q6 35 rfl rfl) _ _ q30
                (@Tropic.Op.subRow q5 _ q6)) 2) _ q28
              have q53 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q7 2) (Tropic.Op.oneRow q5)
              have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q14 11 (1 / 2) 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) _ _ q53
              have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 12 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 11
                (1 / 2) 35 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) 2) _ (@Tropic.Lin.rzTimes q5 q14 _ q31 2)
              have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q54 2) _ q55
              have q57 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q56)
              have q60 := fun (q58 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q58)
              have q61 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) (Classical.byContradiction q60)
              have q62 := Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.spot (Nat.pow 35 0)) q61
              have q65 := Tropic.spot_intro q5 q14 10 (Tropic.Op.sub q5 (HPrime.num p) q6) 35 rfl rfl
              have q66 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HPrime.num p) q6)) (Tropic.Op.leSub q5 (HPrime.num p) q6) this
              have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q65 q66) 2
              have q68 := Tropic.spot_intro q5 q14 12 (Tropic.Op.sub q5 (1 / 2) q2) 35 rfl rfl
              have q69 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) q2)) (Tropic.Op.leSub q5 (1 / 2) q2) (And.left (HPrime.log_bounds p))
              have q70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q68 q69) 2
              have q83 := Tropic.spot_intro q5 q14 5 (Q 200000000) 35 rfl rfl
              have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) _ _ q83 q8 q9 _ (@Tropic.Mag.weak q5 q14 _ _ _ _ q83 q7 _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) (@And.right _ _ (@QS_cmp _))
                (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 _ _ q6 q18)) (@Tropic.checked q5 q14 _ 35 rfl rfl)
              have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ q65 q6 _ (Tropic.spot_intro q5 q14 3 q6 35 rfl rfl) _ _ q30 (@Tropic.Op.subRow q5 _ q6)) _ (@Tropic.Lin.rscale q5 q14 _ _
                (@Tropic.spot_intro q5 q14 6 _ 35 rfl rfl) q7 _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) 1 2 (Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rzTimes q5 q14 _ (@Tropic.Lin.rzNeg q5 q14 _ q28) 2) _
                (@Tropic.Lin.radd q5 q14 q11 _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q5 q14 6 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
              have q100 := fun (q98 : ¬Tropic.Good q5 true false q12) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.sign_cover _ _ q98)
              have q101 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) (Classical.byContradiction q100)
              have q102 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q101 4
              have q103 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (@Tropic.Lin.ofGood q5 q14 _ q11 _ _ _ q65 q66) _ q102
              have q114 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 4)))))))) 35 rfl rfl
              have q117 := fun (q1 : ¬Scale.Mod (u main) q2) => have q47 := (fun (q34 : Tropic.Cmp q5 q23 q2 q12) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) _ _
                (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) q34 (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v (u main))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q35 _ q45) (@Tropic.checked q5 q14 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
                have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 7 q12 35 rfl rfl) q47 :); have q49 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q48 4 :); have q86 := (fun
                (q50 : Tropic.Cmp q5 q23 q2 q13) => have q75 := (fun (q72 : Tropic.Good q5 true false q13) => have q73 := (Tropic.Step.sign_zero _ _ q72 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 _) (@And.right _ _ (HPrime.log_bounds p))) :);
                (Tropic.Step.cmp_link _ _ _ _ q50 (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1) q73 :) :); have q77 := (fun (q51 : ¬Tropic.Cmp q5 q23 q13 q6) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                (Tropic.spot_intro q5 q14 3 q6 35 rfl rfl) q51 :); have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q63 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q64 _
                (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) :); (Tropic.Lin.finish q5 q14 true q13 false (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) 2) (Tropic.Pack.plus
                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                (Nat.pow 35 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot
                (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 1)))) 2)))) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q71) 1 (@Tropic.checked q5 q14 _ 35 rfl rfl) q75 :) :);
                have q78 := (Tropic.Step.cmp_link _ _ _ _ q50 (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) _ _
                (Tropic.spot_intro q5 q14 3 q6 35 rfl rfl) (Classical.byContradiction q77) q78 q24 :); have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q14 _ q23 q2 _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) q13 _
                (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) q50 (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1) q24) _ q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q19) _
                (Tropic.Mag.plus _ _ _ _ q25 _ q80) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) q1 q9 _ q81
                (@Tropic.checked q5 q14 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q84) :) :); have q87 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 8 q13 35 rfl rfl) q86 :);
                have q92 := (fun (q26 : ¬Tropic.Cmp q5 q23 q2 q11) => have q88 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) q26 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 35 8))) q87 (Tropic.Pack.spot (Nat.pow 35 4)) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q49) _ q89 :); (Tropic.Lin.finish q5 q14 false q2 true
                (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                (Nat.pow 35 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 2) (Tropic.Pack.swap
                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))))) (Tropic.Pack.times
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.spot (Nat.pow 35 4)))) q90 0 (@Tropic.checked q5 q14 _ 35 rfl rfl)
                (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1) :) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) (Classical.byContradiction q92)
                (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1) q24 :); have q107 := (fun (q104 : Tropic.Good q5 true false q11) => have q105 := (Tropic.Step.sign_zero _ _ q104 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _)
                (@HPrime.num_two_le p)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1) q105 :) :); have q109 := (fun (q94 : ¬Tropic.Cmp q5 q23 q11 q6) =>
                have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 3 q6 35 rfl rfl) q94 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q95) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 3))) q96 :); (Tropic.Lin.finish q5 q14 true q11 false (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                (Nat.pow 35 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 2)
                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 35 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 4)))
                (Tropic.Lin.plus _ _ _ _ _ q97 _ q103) 0 (@Tropic.checked q5 q14 _ 35 rfl rfl) q107 :) :); have q110 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) (Tropic.Step.cmp_z q5 (Scale.v (u main)) q2 q7 q1) :);
                have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 q11 35 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q6 35 rfl rfl) (Classical.byContradiction q109) q110 q24 :); have q112 := (Tropic.Mag.plus _ _ _ _ q25 _
                (Tropic.Mag.plus _ _ _ _ q93 _ q111) :); have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q19) _ q112 :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q7 35 rfl rfl) _ _
                (Tropic.spot_intro q5 q14 1 q2 35 rfl rfl) q1 q9 _ q113 q114 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q115 q84) :)
              exact Classical.byContradiction q117)
  q := std E.ell
  q_mem := s.standard_mem _

theorem bad_mem (E : EC.Env) (p : HPrime) (hp : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Nat.Primes) (fun ρ => (delta% ρ.2) ∈ E.bad) (Transfer.Prog.push PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty p))) : p ∈ s.primes := by
  have b : p.num ≤ std (E.C : ℝ) := by
    (suffices q0 : ∀ p ∈ E.bad, LE.le (α := ℝ) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) (Nat.cast E.C) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q15 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) ∈ E.bad) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
          (HPrime.nat._proof_1 p) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 (q4.run i)).val) (@Transfer.Prog.models_empty q4.stage) q8 :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q2 (q4.run i)).val) (@Transfer.Prog.models_empty q4.stage) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q9) :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Nat.cast E.C)) _ (fun i => Nat.cast E.C) q10 (@Transfer.tr_std q4.stage ℝ (Nat.cast E.C)) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 _ (q5 q13)) :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.dischargeProof _ _ _ hp _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ p _ q2 (@Transfer.Prog.models_empty q1) q3)) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q17 :)
        exact Transfer.doneClose _ _ q19); clear p hp; intro p hp)
    exact_mod_cast E.bad_le p hp
  rw [s.mem_primes]
  cases s; (set_option backward.isDefEq.respectTransparency false in
            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
            have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
            let q8 := Q 100000000
            have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast E.C))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4
              (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) }) 3 (Tropic.Op.sub q4 (HPrime.num p) q8) 11 rfl rfl
            have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast E.C))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4
              (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) }) 1 q8 11 rfl rfl
            have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast E.C))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4
              (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) }) 4 (HPrime.num p) 11 rfl rfl
            have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 (HPrime.num p) q8)
            have q13 := Tropic.Op.subRow q4 (HPrime.num p) (std (Nat.cast E.C))
            have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ q11 q13
            have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q14
            have q21 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast E.C))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4
              (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) }) 2 (std (Nat.cast E.C)) 11 rfl rfl
            have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast E.C))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4
              (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) }) 5 (Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C))) 11 rfl rfl
            have q23 := Tropic.Op.leSub q4 (HPrime.num p) (std (Nat.cast E.C))
            have q24 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) q23 b
            have q31 := fun (q29 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q8 true q29)
            let q32 := Tropic.Step.two q4
            have q33 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast E.C))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4
              (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) }) 0 (Tropic.Step.one q4) 11 rfl rfl
            have q36 := @Iff.mp _ (¬Tropic.Cmp q4 q32 q8 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
            have q37 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast E.C))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4
              (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
            have q39 := fun (q1 : ¬HPrime.num p ≤ roof main) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HPrime.num p) q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q8) (@Tropic.Step.sign_cover q4 _ q16)) :);
              have q19 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q9 (Classical.byContradiction q18) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q15) (Tropic.Pack.spot (Nat.pow 11 3)) q19 :); have q27 := (fun
              (q7 : ¬Tropic.Promo q4 true q8 (std (Nat.cast E.C))) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q7) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q22 q24) :); (Tropic.Lin.finish q4
              ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast E.C))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (HPrime.num p) q8)
              (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast E.C)))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q25) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q8)
              (@And.left _ _ (@Q_large _))) :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q34 := (Tropic.Mag.weak _ _ _ q32 _ _ q21 _ _ q33 (And.left (trop_std (Nat.cast E.C)))
              (Tropic.Step.cmp_link _ q32 _ _ q28 q31) (Tropic.Mag.rootMark q4 q32) :); have q35 := (Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.weak q4 _ q32 q32 q8 _ q10 _ _ q21 q28 q31 (Tropic.Mag.rootMark q4 q32)) :);
              have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q10 q36 q6 _ q35 q37 :); (Tropic.Mag.finish _ _ q38 :)
            exact Classical.byContradiction q39)

theorem main_n : main.n = pencilWidthN := rfl

end Camp

end OAI.NumberTheory.RankCircuits.Igneous
