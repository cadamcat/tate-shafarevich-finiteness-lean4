-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Setup
import OAI.NumberTheory.RankCircuits.Archive.Bands
import OAI.NumberTheory.RankCircuits.Place.Calibrate

/-!
# Define the stage
-/


noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq NumberField OAI.NumberTheory.EllipticRank.Casting
set_option synthInstance.maxSize 4096

variable {κ : ℝ} {d : Script}

open InfinitePlace in
lemma complex_field (e : Invites d) : IsTotallyComplex d.K := by
  obtain ⟨i,hi⟩ := e.complex
  constructor
  intro v
  rw [← not_isReal_iff_isComplex]
  intro h
  have g := congrArg (embedding_of_isReal h) hi
  rw [map_pow,map_neg,map_one] at g
  linarith [sq_nonneg (embedding_of_isReal h i)]

lemma ramified (p : HPrime) (hp : (nf d).Ram p) :
    p ∈ Igneous.Camp.main.primes := by
  have h : p.num ≤ std ((discr d.K).natAbs : ℝ) := by
    (suffices q0 : ∀ (x4 : Nat.Primes), (@Dvd.dvd ℤ _ (Nat.cast x4.val) (@discr ((field d).K) ((field d).field) (NF.Ram._proof_1 ⟨⟨PUnit.unit, x4⟩, field d⟩))) → @LE.le ℝ _ (Nat.cast x4.val) (Nat.cast (Int.natAbs (discr d.K))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q9 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        have q14 := Script.numberField d
        have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf d) _ (fun i => field d) q4 (@Transfer.tr_std q1 StationField (field d)) :);
          have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => Nat.cast ρ.1.2.val ∣ discr ρ.2.K) _ _ q5 :); have q20 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q7.run i)).val ∣ discr (field d).K) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
          (HPrime.nat._proof_1 p) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q2 (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :);
          have q15 := (@Transfer.tr_std q7.stage ℝ (Nat.cast (Int.natAbs (discr d.K))) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Nat.cast (Int.natAbs (discr d.K)))) _ (fun i => Nat.cast (Int.natAbs
          (discr d.K))) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 _ (q8 q18)) :);
          (Transfer.doneBase q7.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ hp _ q6 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q21 :)
        exact Transfer.doneClose _ _ q23); clear p hp; intro p hp)
    have dv : (p.val : ℤ).natAbs ∣ (discr d.K).natAbs := Int.natAbs_dvd_natAbs.mpr hp
    rw [Int.natAbs_natCast] at dv
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero d.K)) dv
  rw [Igneous.Camp.mem_primes]
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   let q8 := Q 100000000
   have q9 := Script.numberField d
   have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast (Int.natAbs (discr d.K))))) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) }) 3 (Tropic.Op.sub q4 (HPrime.num p) q8) 11 rfl rfl
   have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast (Int.natAbs (discr d.K))))) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) }) 1 q8 11 rfl rfl
   have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast (Int.natAbs (discr d.K))))) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) }) 4 (HPrime.num p) 11 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 (HPrime.num p) q8)
   have q14 := Tropic.Op.subRow q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K))))
   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ q12 q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q15
   have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast (Int.natAbs (discr d.K))))) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) }) 2 (std (Nat.cast (Int.natAbs (discr d.K)))) 11 rfl rfl
   have q23 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast (Int.natAbs (discr d.K))))) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) }) 5 (Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs
     (discr d.K))))) 11 rfl rfl
   have q24 := Tropic.Op.leSub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K))))
   have q25 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) q24 h
   have q32 := fun (q30 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q8 true q30)
   let q33 := Tropic.Step.two q4
   have q34 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast (Int.natAbs (discr d.K))))) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) }) 0 (Tropic.Step.one q4) 11 rfl rfl
   have q35 := And.left (trop_std (Nat.cast (Int.natAbs (discr d.K))))
   have q38 := @Iff.mp _ (¬Tropic.Cmp q4 q33 q8 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q39 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast (Int.natAbs (discr d.K))))) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 (HPrime.num p) q8) (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q41 := fun (q1 : ¬HPrime.num p ≤ Igneous.Camp.roof Igneous.Camp.main) => have q19 := (fun (q17 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HPrime.num p) q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q8)
     (@Tropic.Step.sign_cover q4 _ q17)) :); have q20 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 (Classical.byContradiction q19) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q16) (Tropic.Pack.spot
     (Nat.pow 11 3)) q20 :); have q28 := (fun (q7 : ¬Tropic.Promo q4 true q8 (std (Nat.cast (Int.natAbs (discr d.K))))) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q7) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q23 q25) :); (Tropic.Lin.finish q4
     ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q8) fun h => std (Nat.cast (Int.natAbs (discr d.K))))) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (HPrime.num p) q8)
     (Tropic.fork q4 4 (fun h => HPrime.num p) fun h => Tropic.Op.sub q4 (HPrime.num p) (std (Nat.cast (Int.natAbs (discr d.K)))))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q8 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q26) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q8) (@And.left _ _
     (@Q_large _))) :) :); have q29 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28) :); have q36 := (Tropic.Mag.weak _ _ _ q33 _ _ q22 _ _ q34 q35 (Tropic.Step.cmp_link _ q33 _ _ q29 q32) (Tropic.Mag.rootMark q4 q33) :);
     have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.weak q4 _ q33 q33 q8 _ q11 _ _ q22 q29 q32 (Tropic.Mag.rootMark q4 q33)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q11 q38 q6 _ q37 q39 :);
     (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

open StageSize Igneous.Camp in
private theorem limits (big : 10^12 ≤ κ) (e : Invites d) (h : Hall) (k : Kit d.K) :
    StageLimits (data κ d h (@Transfer.Prog.read (PUnit.{1}) (fun (ρ : PUnit.{1}) => @Kit d.K _ (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact Script.numberField d))) (fun ρ => k) Transfer.Prog.empty (NF.kits (nf d)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                 have q2 := Script.numberField d
                                 exact Transfer.Prog.fits _ (fun ρ => Kit d.K) (fun ρ => k) _ (NF.kits (nf d)) _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1
                                   (@Transfer.tr_std _ _ _)))))) main.primes) where
  complex := by
    dsimp only [data]
    (suffices q0 : @IsTotallyComplex ((field d).K) ((field d).field) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
        have q3 := @Transfer.tr_std ShelfModel.Stage.first StationField (field d)
        have q4 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf d) _ (fun i => field d) q2 q3
        have q5 := Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q4
        exact Transfer.finish _ _ q5 (fun (q1 : ShelfModel.Sample) => q0))); exact complex_field e
  bound_K0 := by
    change 10^12 ≤ std κ ∧ std κ ≼ 1
    exact ⟨by (suffices q0 : Nat.cast (nat_lit 10) ^ OfNat.ofNat (nat_lit 12) ≤ κ from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                  have q3 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 12 10
                  have q4 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 10)
                  have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 10 _ (fun i => Nat.cast 10) q1 q4
                  have q6 := Transfer.Prog.rep_read _ _ _ _ _ q3 _ q5
                  have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((10 ^ 12 : (Hy ℝ)) :) _ ((fun i => Nat.cast 10 ^ 12 : (ShelfModel.Sample → ℝ)) :) q1 q6
                  have q8 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std κ) _ (fun i => κ) q7 (@Transfer.tr_std ShelfModel.Stage.first ℝ κ)
                  have q9 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8
                  exact Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0))); exact big, by 
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have q3 := fun (q1 : ¬Grow 2 (std κ) 1) => q1 (@And.left _ _ (@trop_std κ))
                                          exact Classical.byContradiction q3)⟩
  bar := rfl
  n := e.precision
  lanes := by
    change (hcard (lanes d h) : ℝˢ) ≤ _
    rw [show (hcard (lanes d h) : ℝˢ) = hcard h.I * (hcard d.S : ℝˢ) by
      (suffices q0 : ∀ (capture capture_1 : Type), Nat.cast (Nat.card (capture × capture_1)) = HMul.hMul (α := ℝ) (Nat.cast (Nat.card capture)) (Nat.cast (Nat.card capture_1)) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (lanes d h))
          have q13 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard h.I)) (hnatCast (hcard d.S))
          have q14 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard h.I)
          have q18 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard d.S)
          have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 h.I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ h.I _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 h.I) _ q7 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard h.I) _ (fun i => Nat.card (q2 i))
            (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard h.I)) _ (fun i => Nat.cast (Nat.card (q2 i))) (@Transfer.Prog.models_empty q1)
            (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q16) :); have q27 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 d.S q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ d.S _ q4 q7 q5 :);
            have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (lanes d h) _ (fun i => q2 i × q4 i)
            (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (lanes d h)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (lanes d h)) _ (fun i =>
            Nat.card (q2 i × q4 i)) (@Transfer.Prog.models_empty q1) q11 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ d.S _ q4 (@Transfer.Prog.models_empty q1) q5 :);
            have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 d.S) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard d.S) _ (fun i => Nat.card (q4 i)) (@Transfer.Prog.models_empty q1) q20 :);
            have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard d.S)) _ (fun i => Nat.cast (Nat.card (q4 i))) q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q21) :); have q23 := (Transfer.tr_eq _ _ (hnatCast
            (hcard (lanes d h))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q12) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q22) :); have q25 := (fun (q24 : ShelfModel.Sample) => q0 (q2 q24) (q4 q24) :); (Transfer.doneBase q1 _
            (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
          exact Transfer.doneClose _ _ q31); intro capture capture); simp [Nat.card_prod]]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (hcard h.I)
     let q3 : (Hy ℝ) := hnatCast (hcard d.S)
     let q4 := q2 * q3
     let q5 := Cloud 640000000
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
     let q13 := Tropic.Step.two q8
     let q14 := Cloud 650000000
     let q15 := Q 100000000
     let q16 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q5) fun h => q2)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q3) fun h => q4)
                                        (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q14) fun h => q14))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 q15) (Tropic.fork q8 8 (fun h => q15) fun h => Q 1000000000000))
       (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 (Q 1000000000000)) fun h => Tropic.Op.sub q8 q4 q5) (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 q2 q15) fun h => Tropic.Op.sub q8 q3 q14))) }
     have q17 := Tropic.spot_intro q8 q16 11 (Tropic.Op.sub q8 q4 q5) 19 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q8 q16 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 4 q4 19 rfl rfl) (Tropic.Op.subRow q8 q4 q5)
     have q19 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q18)
     have q28 := @Nat.le_of_ble_eq_true (Nat.succ 640000000) 650000000 rfl
     have q29 := @Iff.mp _ (¬Tropic.Cmp q8 q14 q5 q9) (@Iff.refl _) (Cloud_gap q28)
     have q34 := Tropic.spot_intro q8 q16 5 (Tropic.Step.cost q8 q14) 19 rfl rfl
     have q35 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q15) (Q 1000000000000))
     have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
     have q37 := @Iff.mp _ (¬Tropic.Cmp q8 (Igneous.expJ 1000000) q14 q9) (@Iff.refl _) (Igneous.spire_cloud 650000000)
     have q38 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q15) (Q 1000000000000))
     have q39 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q8 q16 6 q14 19 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q37) q38
     have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q34 q36) _ q39
     have q43 := fun (q41 : Tropic.Good q8 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q15 true q41)
     have q44 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q8 q16 8 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 7 _ 19 rfl rfl) (Tropic.Step.cost_lb q8 q15) q43 q38
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q16 _ q15 _ (@Tropic.spot_intro q8 q16 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q35))) _ q44
     have q48 := Tropic.spot_intro q8 q16 12 (Tropic.Op.sub q8 q2 q15) 19 rfl rfl
     have q49 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q2 q15)) (Tropic.Op.leSub q8 q2 q15) (Hall.bound h)
     have q64 := Tropic.spot_intro q8 q16 13 (Tropic.Op.sub q8 q3 q14) 19 rfl rfl
     have q65 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q3 q14)) (Tropic.Op.leSub q8 q3 q14) (Invites.spectators e)
     have q80 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))))) 19 rfl rfl
     have q82 := Tropic.spot_intro q8 q16 9 (Q 1000000000000) 19 rfl rfl
     have q83 := @Nat.le_of_ble_eq_true (Nat.succ 100000000) 1000000000000 rfl
     have q84 := @Iff.mp _ (¬Tropic.Cmp q8 q15 (Q 1000000000000) q9) (@Iff.refl _) (Q_gap q83)
     have q85 := Tropic.Mag.weak _ _ _ q13 _ _ q82 _ _ (@Tropic.spot_intro q8 q16 10 _ 19 rfl rfl) (Tropic.Step.cost_lb q8 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q84) q38
     have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q16 _ _ _ (@Tropic.spot_intro q8 q16 10 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q35)) _ q85
     have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q16 _ _ (@Tropic.Mag.ofOne q8 q16 _ (Tropic.spot_intro q8 q16 0 q9 19 rfl rfl))) _ q86
     have q88 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))) 19 rfl rfl
     have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 0 q9 19 rfl rfl) _ _ q82 q84 q11 _ q87 q88
     have q90 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 1000000000000) q14 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
     have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 6 q14 19 rfl rfl) q90 q11 _ (@Tropic.Mag.plus q8 q16 _ _ (@Tropic.Mag.ofUnit q8 q16 _ _ (@Tropic.Mag.ofOne q8 q16 _
       (Tropic.spot_intro q8 q16 0 q9 19 rfl rfl))) _ q40) (@Tropic.checked q8 q16 _ 19 rfl rfl)
     have q93 := fun (q1 : ¬q4 ≤ q5) => have q23 := (fun (q21 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q5) (@Tropic.Step.sign_cover q8 _ q21)) :);
       have q24 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 (Classical.byContradiction q23) :); have q27 := (fun (q12 : ¬Tropic.Cmp q8 q13 q5 q4) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q16 4 q4 19 rfl rfl) q12 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q20 (Tropic.Pack.spot (Nat.pow 19 11)) q24 :); (Tropic.Lin.finish q8 q16 true q5 true
       (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q8 _ 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 11)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q25) 0
       (@Tropic.checked q8 q16 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q5) (@And.left _ _ (@Cloud_growth _))) :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) :);
       have q31 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q16 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 4 q4 19 rfl rfl) (@Eq.refl (Hy ℝ) q4) q30 :);
       have q32 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q15) (Q 1000000000000)) _ q31 :); have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _
       (@Tropic.spot_intro q8 _ 0 q9 19 rfl rfl))) _ q32 :); have q55 := (fun (q52 : Tropic.Good q8 true true q2) => have q53 := (Tropic.Step.sign_zero q8 q2 (trop_hnatCast (hcard h.I)) q52 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Step.prod_left q8 q2 q3 q4 rfl q53) :) :); have q57 := (fun (q46 : ¬Tropic.Cmp q8 q13 q2 q15) => have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q16 8 q15 19 rfl rfl) q46 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))
       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q48 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q16 _ q2 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 12 _ 19 rfl rfl) q15 _
       (Tropic.spot_intro q8 q16 8 q15 19 rfl rfl) q2 _ (Tropic.spot_intro q8 q16 2 q2 19 rfl rfl) (@Tropic.Op.subRow q8 q2 q15))) _ q50 :); (Tropic.Lin.finish q8 q16 true q2 true (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.spot_intro q8 q16 2 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) q51 0 (@Tropic.checked q8 q16 _ 19 rfl rfl) q55 :) :); have q60 := (fun
       (q58 : Tropic.Good q8 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Step.prod_left q8 q2 q3 q4 rfl q58) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q16 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 8 q15 19 rfl rfl) (Classical.byContradiction q57) q60 q38 :); have q71 := (fun (q68 : Tropic.Good q8 true true q3) => have q69 := (Tropic.Step.sign_zero q8 q3
       (trop_hnatCast (hcard d.S)) q68 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Step.prod_right q8 q2 q3 q4 rfl q69) :) :); have q73 := (fun
       (q62 : ¬Tropic.Cmp q8 q13 q3 q14) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q16 6 q14 19 rfl rfl) q62 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 6))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q64 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q16 _ q3 _ (@Tropic.Lin.radd q8 q16 _ _
       (@Tropic.spot_intro q8 q16 13 _ 19 rfl rfl) q14 _ (Tropic.spot_intro q8 q16 6 q14 19 rfl rfl) q3 _ (Tropic.spot_intro q8 q16 3 q3 19 rfl rfl) (@Tropic.Op.subRow q8 q3 q14))) _ q66 :); (Tropic.Lin.finish q8 q16 true q3 true
       (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q8 q16 3 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q67 0 (@Tropic.checked q8 q16 _ 19 rfl rfl) q71 :) :);
       have q76 := (fun (q74 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Step.prod_right q8 q2 q3 q4 rfl q74) :);
       have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 3 q3 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 6 q14 19 rfl rfl) (Classical.byContradiction q73) q76 q38 :); have q78 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q8 q16 _ q13 q5 _ (Tropic.spot_intro q8 q16 1 q5 19 rfl rfl) q4 _ (Tropic.spot_intro q8 q16 4 q4 19 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) q38) _
       (Tropic.Mag.plus _ _ _ _ q61 _ q77) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q33 _ q40) _ (Tropic.Mag.plus _ _ _ _ q45 _ q78) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q16 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q5 19 rfl rfl) q29 q11 _ q79 q80 :); have q92 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q89) q91 :); (Tropic.Mag.finish _ _ q92 :)
     exact Classical.byContradiction q93)
  q_mem := main.standard_mem two
  small := inferInstanceAs (main.u.Light main.primes)
  num p hp := (main.mem_primes p).mp hp
  log_dg := by
    change U.Mod (hlog (nf d).dg)
    rw [show hlog (nf d).dg = std (Real.log (Module.finrank ℚ d.K)) by (suffices q0 : Real.log (Nat.cast (Module.finrank ℚ (field d).K)) = Real.log (Nat.cast (Module.finrank ℚ d.K)) from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                           have q2 := @Transfer.tr_std ShelfModel.Stage.first StationField (field d)
                                                                           have q3 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf d) _ (fun i => field d) q1 q2
                                                                           have q4 := Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 (nf d)) _ q3
                                                                           have q5 := NF.dg._proof_2 (⟨PUnit.unit, field d⟩)
                                                                           have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.dg (nf d)) _ (fun i => Nat.cast (Module.finrank ℚ (field d).K)) q1 q4
                                                                           have q7 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (NF.dg (nf d))) _ q6
                                                                           have q8 := @to_charZero _ _ (Script.numberField d)
                                                                           have q9 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Real.log (Nat.cast (Module.finrank ℚ d.K)))
                                                                           have q10 := Transfer.tr_eq _ _ (hlog (NF.dg (nf d))) _ _ _ q7 q9
                                                                           exact Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0))); rfl]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @to_charZero _ _ (Script.numberField d)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 200000000
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
     have q9 := Tropic.Step.cmp_link q5 (Scale.v U) q6 (Tropic.Step.one q5) (@And.right _ _ (@QS_cmp _)) q8
     have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std (Real.log (Nat.cast (Module.finrank ℚ d.K))) }) 0 (Tropic.Step.one q5) 5 rfl rfl
     have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std (Real.log (Nat.cast (Module.finrank ℚ d.K))) }) 1 (std (Real.log (Nat.cast (Module.finrank ℚ d.K)))) 5 rfl rfl
     have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std (Real.log (Nat.cast (Module.finrank ℚ d.K))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
     have q16 := fun (q1 : ¬Scale.Mod U (std (Real.log (Nat.cast (Module.finrank ℚ d.K))))) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v U) (std (Real.log (Nat.cast (Module.finrank ℚ d.K)))) (Tropic.Step.one q5) q1 :);
       have q13 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q11 _ _ q10 (@And.left _ _ (@trop_std _)) q12 (Tropic.Mag.twoMark q5 (Scale.v U)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :);
       (Tropic.Mag.finish _ _ q15 :)
     exact Classical.byContradiction q16)
  rd := by
    change U.Mod (nf d).rd
    rw [show (nf d).rd = std (rdLog d.K) by (suffices q0 : @Eq ℝ (@rdLog ((field d).K) ((field d).field) (NF.kits._proof_1 ⟨PUnit.unit, field d⟩)) (rdLog d.K) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                have q2 := @Transfer.tr_std ShelfModel.Stage.first StationField (field d)
                                                have q3 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf d) _ (fun i => field d) q1 q2
                                                have q4 := Transfer.Prog.rep_read _ _ _ _ _ (NF.rd._proof_1 (nf d)) _ q3
                                                have q5 := Script.numberField d
                                                have q6 := @Transfer.tr_std ShelfModel.Stage.first ℝ (rdLog d.K)
                                                exact Transfer.finish _ _ (Transfer.tr_eq _ _ (NF.rd (nf d)) _ _ _ q4 q6) (fun (q7 : ShelfModel.Sample) => q0))); rfl]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := Script.numberField d
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 200000000
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
     have q9 := Tropic.Step.cmp_link q5 (Scale.v U) q6 (Tropic.Step.one q5) (@And.right _ _ (@QS_cmp _)) q8
     have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std (rdLog d.K) }) 0 (Tropic.Step.one q5) 5 rfl rfl
     have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std (rdLog d.K) }) 1 (std (rdLog d.K)) 5 rfl rfl
     have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std (rdLog d.K) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
     have q16 := fun (q1 : ¬Scale.Mod U (std (rdLog d.K))) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v U) (std (rdLog d.K)) (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q11 _ _ q10 (@And.left _ _
       (@trop_std _)) q12 (Tropic.Mag.twoMark q5 (Scale.v U)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
     exact Classical.byContradiction q16)
  kit := by
    change U.Mod ((nf d).kitCost (@Transfer.Prog.read (PUnit.{1}) (fun (ρ : PUnit.{1}) => @Kit d.K _ (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      exact Script.numberField d))) (fun ρ => k) Transfer.Prog.empty (NF.kits (nf d)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                      have q2 := Script.numberField d
                                      exact Transfer.Prog.fits _ (fun ρ => Kit d.K) (fun ρ => k) _ (NF.kits (nf d)) _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1
                                        (@Transfer.tr_std _ _ _)))))))
    rw [show (nf d).kitCost (@Transfer.Prog.read (PUnit.{1}) (fun (ρ : PUnit.{1}) => @Kit d.K _ (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact Script.numberField d))) (fun ρ => k) Transfer.Prog.empty (NF.kits (nf d)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                 have q2 := Script.numberField d
                                 exact Transfer.Prog.fits _ (fun ρ => Kit d.K) (fun ρ => k) _ (NF.kits (nf d)) _ q1 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1
                                   (@Transfer.tr_std _ _ _)))))) = std k.cost by 
                                                 (suffices q0 : k.cost = k.cost from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q1 := Script.numberField d
                                                     have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                     have q3 := Transfer.Prog.fits _ (fun ρ => Kit d.K) (fun ρ => k) _ (NF.kits (nf d)) _ q2 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q2
                                                       (@Transfer.tr_std _ _ _)))
                                                     let q4 := Transfer.Prog.read PUnit.{1} (fun ρ => Kit d.K) (fun ρ => k) Transfer.Prog.empty (NF.kits (nf d)) q3
                                                     have q5 := Transfer.Prog.rep_read _ _ _ _ _ (NF.kitCost._proof_2 (nf d) q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q2
                                                       (@Transfer.tr_std _ _ _)) (@Transfer.Prog.rep_read _ (PUnit.{1}) _ _ _ _ q3 _ q2))
                                                     have q6 := Transfer.tr_eq _ _ (NF.kitCost (nf d) q4) _ _ _ q5 (@Transfer.tr_std ShelfModel.Stage.first ℝ k.cost)
                                                     exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := Script.numberField d
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 200000000
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
     have q9 := Tropic.Step.cmp_link q5 (Scale.v U) q6 (Tropic.Step.one q5) (@And.right _ _ (@QS_cmp _)) q8
     have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std k.cost }) 0 (Tropic.Step.one q5) 5 rfl rfl
     have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std k.cost }) 1 (std k.cost) 5 rfl rfl
     have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => std k.cost }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
     have q16 := fun (q1 : ¬Scale.Mod U (std k.cost)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v U) (std k.cost) (Tropic.Step.one q5) q1 :); have q13 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q11 _ _ q10 (@And.left _ _
       (@trop_std _)) q12 (Tropic.Mag.twoMark q5 (Scale.v U)) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
     exact Classical.byContradiction q16)
  ram _ := ramified _

public theorem build (big : 10^12 ≤ κ) (e : Invites d) (h : Hall) :
    ∃ u : Setup, u.κ = κ ∧ u.d = d ∧ u.h = h := by
  obtain ⟨k,_⟩ := AdFrame.kit d.K
  exact ⟨⟨κ,d,h,e,big,_,_,limits big e h k,Igneous.Camp.main.standard_mem⟩,rfl,rfl,rfl⟩

end OAI.NumberTheory.ShaFiniteness.Init
