-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.EllipticRank.ScaleEj
import all OAI.NumberTheory.RankCircuits.ScaleSeq

public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Clock bit length. -/
def bit : ℕˢ := Qbits 510000000 / 1048576

/-- Clock size unit. A small standard power of Q510M. -/
@[expose] def n : ℕˢ := 2 ^ bit

/-- Geometry power unit. -/
@[expose] def N0 : ℕˢ := n ^ 128

/-- Ballast dimension. -/
@[expose] def ballast : ℕˢ := N0 ^ 200

theorem bit_split : bit * 1048576 = Qbits 510000000 := by
  suffices h : (1048576 : ℕˢ) ∣ Qbits 510000000 by
    unfold bit
    (suffices q0 : ∀ (capture : ℕ), (@Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) (Nat.cast (nat_lit 1048576)) capture) → capture / Nat.cast (nat_lit 1048576) * Nat.cast (nat_lit 1048576) = capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := Qbits 510000000
        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1048574)
        let q6 : (Obj.El (fixed ℕ)) := 1048576
        have q23 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.cast 1048576) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 1048576)) :);
          have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 q7 q3 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q8 :);
          have q10 := (Transfer.tr_rewrite _ _ (@internal_dvd ℕ Nat.instMonoid q6 q4) _ q9 :); have q20 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.cast 1048576 ∣ q2 (q11.run i)) =>
          have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv q4 q6) _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q11.stage)
          (@Rep.reidx q1 _ _ q4 q2 q3 q11)) (@Transfer.tr_std _ ℕ _)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q4 / q6) _ (fun i => q2 (q11.run i) / Nat.cast 1048576)
          (@Transfer.Prog.models_empty q11.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.cast 1048576) q14 (@Transfer.tr_std q11.stage ℕ (Nat.cast 1048576)) :);
          have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (q4 / q6) q6) _ q15 :); have q17 := (Transfer.tr_eq _ _ _ _ _ _ q16 (Rep.reidx q3 q11) :); have q19 := (Transfer.finish _ _ q17 (fun
          (q18 : ShelfModel.Sample) => q0 _ (q12 q18)) :); (Transfer.doneBase q11.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
        exact Transfer.doneClose _ _ q23); clear h; intro capture h)
    exact Nat.div_mul_cancel h
  generalize hi : 510000000 = i
  rw [Qbits_def]
  have hl : (20 : ℕˢ) ≤ idx := by
    exact_mod_cast (show (20 : ℝˢ) ≤ idx by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             have q5 := Tropic.spot_intro q4 ({ base := 47, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 20) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 20 (hnatCast idx))
                                               fun h => hnatCast idx) }) 0 20 47 rfl rfl
                                             have q6 := Tropic.spot_intro q4 ({ base := 47, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 20) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 20 (hnatCast idx))
                                               fun h => hnatCast idx) }) 1 (Tropic.Step.one q4) 47 rfl rfl
                                             have q7 := Tropic.Lin.rscale _ _ _ _ q5 _ _ q6 _ _ (Tropic.Op.castRow q4 20)
                                             have q8 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 47 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 47 rfl rfl) _ _ q5 (@Tropic.Op.subRow q4 _ _))
                                             have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ q8
                                             have q10 := Tropic.Lin.ofSmall _ _ true _ true _ _ q6 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ idx_growth)))
                                             have q11 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) q10 20
                                             have q15 := Tropic.spot_intro q4 ({ base := 47, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 20) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 20
                                               (hnatCast idx)) fun h => hnatCast idx) }) 2 (Tropic.Op.sub q4 20 (hnatCast idx)) 47 rfl rfl
                                             have q20 := fun (q1 : @Not (@LE.le (Obj.El (fixed ℝ)) _ 20 (hnatCast idx))) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 20 (hnatCast idx))) => q1 (@Iff.mpr _ _
                                               (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q12)) :); have q16 := (Tropic.Lin.ofGood _ _ _ (hnatCast idx) _ _ _ q15 (Classical.byContradiction q14) :);
                                               have q17 := (Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 47 2)) q16 :); have q18 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hnatCast idx) _ q9) _ q17 :);
                                               (Tropic.Lin.finish q4 ({ base := 47, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 20) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 20 (hnatCast idx))
                                                  fun h => hnatCast idx) }) true (hnatCast idx) true (Tropic.Pack.spot (Nat.pow 47 3)) (@Tropic.spot_intro _ _ 3 _ 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 1)) 20)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))) 20) (Tropic.Pack.spot (Nat.pow 47 2)))) q18 0 (@Tropic.checked q4 _ _ 47 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _)
                                               (@And.left _ _ idx_growth)) :)
                                             exact Classical.byContradiction q20))
  generalize idx = x at hl ⊢
  (suffices q0 : ∀ (x5 : ℕ), (Nat.cast (nat_lit 20) ≤ x5) → @Exists ℕ (fun (c : ℕ) => @Eq ℕ (Nat.cast (nat_lit 2) ^ x5 ^ (i + OfNat.ofNat (nat_lit 1))) (@HMul.hMul ℕ ℕ ℕ
     (@instHMul ℕ Nat.instCommSemiring.toMonoidWithZero.toMulOneClass.toMul) (Nat.cast (nat_lit 1048576)) c)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
      have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q15 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (x ^ (i + 1) :)
      have q17 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (i + 1) x
      have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1048574)
      have q31 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 20 _ (fun i => Nat.cast 20) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 20)) :); have q29 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q28 := (fun
        (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Nat.cast 20 ≤ q2 (q8.run i)) => have q24 := (fun (q10 : Obj.El (fixed ℕ)) (q11 : Reidx q8.stage) (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11.stage q10 q12) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℕ (Nat.cast 2)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ x _ (fun i => q2 (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (x ^ (i + 1) :) _ (fun i_1 => q2
        (q8.run (q11.run i_1)) ^ (i + 1) :) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) :); have q21 := (@instMulHy._proof_1 ℕ Nat.instCommSemiring.toMonoidWithZero.toMulOneClass.toMul 1048576 q10 :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ q21 _ (@Transfer.Prog.models_push _ _ _ _ _ q10 _ q12 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std _ ℕ _)) q13) :);
        (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q19) q22 :) :); have q25 := (@Transfer.tr_ex q8.stage (fixed ℕ) (fun i => ℕ) ((fun c => 2 ^ x ^ (i + 1) = 1048576 * c : (Obj.El (fixed ℕ) → Prop)) :) ((fun i_1 c =>
        Nat.cast 2 ^ q2 (q8.run i_1) ^ (i + 1) = Nat.cast 1048576 * c : (ShelfModel.Sample → ℕ → Prop)) :) (@Transfer.tr_std q8.stage Type ℕ) q24 :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0 _ (q9 q26)) :);
        (Transfer.doneBase q8.stage _ q27 :) :); (Transfer.dischargeProof _ _ _ hl _ q7 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
      exact Transfer.doneClose _ _ q31); clear x hl; intro x hl)
  simp at hl ⊢
  exact pow_dvd_pow 2 (show 20 ≤ x ^ (i+1) from
    hl.trans (le_self_pow₀ (by omega) (by omega)))

theorem bit_trigger : (bit : ℝˢ) * 1048576 = Qbits 510000000 := by exact_mod_cast bit_split

theorem n_split : n ^ 1048576 = QN 510000000 := by
  rw [n, QN, ←bit_split]
  suffices ∀ (x : ℕˢ) (k : ℕ), ((2 : ℕˢ) ^ x)^k = 2 ^ (x * ↑k) by
    exact this _ _
  intro x k
  (suffices q0 : ∀ (x : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) x ^ k = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (x * Nat.cast k) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q5 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow k ((2 ^ x : (Obj.El (fixed ℕ))) :)
      have q8 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (x * Nat.cast k)
      have q19 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q17 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 x) _ (@Transfer.Prog.models_push q1 _ _ _ _ x _ q2 (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ x : (Obj.El (fixed ℕ))) :) _ ((fun i =>
        Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Nat.cast k) _ (fun i => Nat.cast k) q10 (@Transfer.tr_std q1 ℕ (Nat.cast k)) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat x
        (Nat.cast k)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (x * Nat.cast k) _ (fun i => q2 i * Nat.cast k) q9 q12 :); have q14 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q7)
        (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q13) :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
      exact Transfer.doneClose _ _ q19); clear x; intro x)
  simp
  exact (pow_mul 2 x k).symm

theorem n_trigger : 0 < (n : ℝˢ) ∧ (n : ℝˢ)^1048576 = Q 510000000 := by
  constructor
  · unfold n
    (suffices q0 : ∀ (capture : ℕ), @LT.lt ℝ _ 0 (Nat.cast (Nat.cast (nat_lit 2) ^ capture)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q6 := @hnatCast._proof_1 ℝ Real.instNatCast ((2 ^ bit : (Obj.El (fixed ℕ))) :)
        have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q13 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 bit q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 bit) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ bit : (Obj.El (fixed ℕ))) :) _ ((fun i =>
          Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((hnatCast (2 ^ bit) : (Hy ℝ)) :) _ ((fun i => Nat.cast
          (Nat.cast 2 ^ q2 i) : (ShelfModel.Sample → ℝ)) :) q4 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q8) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ q10 (fun
          (q11 : ShelfModel.Sample) => q0 (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
        exact Transfer.doneClose _ _ q15); intro capture)
    positivity
  · rw [←hnatCast_pow, n_split]; rfl

theorem hlog_n_trigger : hlog (n : ℝˢ) * 1048576 = hlog (Q 510000000) := by
  rw [←n_trigger.2]
  (suffices q0 : ∀ (capture : ℕ), Real.log (Nat.cast capture) * Nat.cast (nat_lit 1048576) = Real.log (Nat.cast capture ^ OfNat.ofNat (nat_lit 1048576)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 : (Hy ℝ) := hnatCast n
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1048574)
      have q6 := @instMulHy._proof_1 ℝ Real.instMul (hlog q4) 1048576
      let q13 := q4 ^ 1048576
      have q14 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 1048576 q4
      have q24 := fun (q1 : ShelfModel.Stage) => have q15 := (@Transfer.Prog.models_empty q1 :); have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q4) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q4) _ (fun i => Real.log (Nat.cast (q2 i)))
        (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1048576 _ (fun i => Nat.cast 1048576) q11 (@Transfer.tr_std q1 ℝ (Nat.cast 1048576)) :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q9 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q13 _ ((fun i => Nat.cast (q2 i) ^ 1048576 : (ShelfModel.Sample → ℝ)) :) q15 q16 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q13) _ q17 :); have q19 := (Transfer.tr_eq _ _ _ (hlog q13) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q12) q18 :); have q21 := (Transfer.finish _ _ q19 (fun
        (q20 : ShelfModel.Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
      exact Transfer.doneClose _ _ q24); intro capture)
  rw [Real.log_pow]
  rw [mul_comm]

theorem N0_trigger : (N0 : ℝˢ) = (n : ℝˢ) ^ 128 :=
  hnatCast_pow _ _

theorem hlog_N0_trigger : hlog (N0 : ℝˢ) = 128 * hlog (n : ℝˢ) := by
  rw [N0_trigger]
  (suffices q0 : ∀ (capture : ℕ), Real.log (Nat.cast capture ^ OfNat.ofNat (nat_lit 128)) = Nat.cast (nat_lit 128) * Real.log (Nat.cast capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 : (Hy ℝ) := hnatCast n
      let q5 := q4 ^ 128
      have q6 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 128 q4
      have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 126)
      have q23 := fun (q1 : ShelfModel.Stage) => have q10 := (@Transfer.Prog.models_empty q1 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 128 _ (fun i => Nat.cast 128) q10 (@Transfer.tr_std q1 ℝ (Nat.cast 128)) :);
        have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ ((fun i => Nat.cast (q2 i) ^ 128 : (ShelfModel.Sample → ℝ)) :) q10 q11 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q5) _ q12 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q4) _ q9 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q4) _
        (fun i => Real.log (Nat.cast (q2 i))) q15 q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 128 (hlog q4)) _ q17 :); have q20 := (Transfer.finish _ _ (Transfer.tr_eq _ _
        (hlog q5) _ _ _ q13 q18) (fun (q19 : ShelfModel.Sample) => q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
      exact Transfer.doneClose _ _ q23); intro capture)
  simp only [Real.log_pow]

theorem ballast_trigger : (ballast : ℝˢ) = (N0 : ℝˢ) ^ 200 :=
  hnatCast_pow _ _

example : 1 ≺ₐ[(ballast : ℝˢ)] Ej 1 ∧ 1 ≺ (n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : (Hy ℝ) := hnatCast ballast
                                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q4 : (Hy ℝ) := hnatCast n
                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                          let q8 := Tropic.Step.one q7
                                                          have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                          let q11 := Tropic.Step.two q7
                                                          let q12 := Q 510000000
                                                          let q13 := q4 ^ 1048576
                                                          let q14 := Tropic.Step.cost q7 q2
                                                          let q15 : (Hy ℝ) := hnatCast N0
                                                          let q16 := q15 ^ 200
                                                          let q17 := q4 ^ 128
                                                          let q18 := Ej 0
                                                          let q19 : (Tropic.Basis q7) := { base := 53254295, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q12) (Tropic.fork q7 2
                                                                                             (fun h => q4) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => q2) (Tropic.fork q7 6 (fun h => q15) fun h => q16)))
                                                                                             (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q17) fun h => Tropic.Step.cost q7 q18) (Tropic.fork q7 10 (fun h => q18) fun h =>
                                                            Ej 1)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 q2 q16) fun h => Tropic.Op.sub q7 q15 q17) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 q13 q12) fun h =>
                                                            Tropic.Op.sub q7 q18 q12))) }
                                                          have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 0 q8 53254295 rfl rfl)
                                                          have q21 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q20)
                                                          have q24 := Tropic.spot_intro q7 q19 11 (Ej 1) 53254295 rfl rfl
                                                          have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 1 rfl)
                                                          have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q18 (Ej 1) q8) (@Iff.refl _) q25
                                                          have q27 := Tropic.Mag.scaleLB _ _ q18 _ _ (Tropic.spot_intro q7 q19 4 q14 53254295 rfl rfl)
                                                          have q29 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q20) 25
                                                          have q32 := fun (q30 : Tropic.Good q7 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q30)
                                                          have q38 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 12 _ 53254295 rfl rfl) q16 _
                                                            (Tropic.spot_intro q7 q19 7 q16 53254295 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 5 q2 53254295 rfl rfl) (@Tropic.Op.subRow q7 q2 q16)))
                                                          have q40 := Tropic.spot_intro q7 q19 12 (Tropic.Op.sub q7 q2 q16) 53254295 rfl rfl
                                                          have q41 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q16) ballast_trigger)
                                                          have q45 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 13 _ 53254295 rfl rfl) q17 _
                                                            (Tropic.spot_intro q7 q19 8 q17 53254295 rfl rfl) q15 _ (@Tropic.spot_intro q7 q19 6 q15 53254295 rfl rfl) (@Tropic.Op.subRow q7 q15 q17)))
                                                          have q47 := Tropic.spot_intro q7 q19 13 (Tropic.Op.sub q7 q15 q17) 53254295 rfl rfl
                                                          have q48 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q15 q17) N0_trigger)
                                                          let q51 := Tropic.Step.zero q7
                                                          have q54 := fun (q50 : Tropic.Good q7 true true q17) => have q52 := (Tropic.Step.of_zero q7 q4 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q4 q17 127 rfl)
                                                            (@Tropic.Step.sign_zero q7 q17 (@Tropic.Step.pow_even q7 q4 q17 64 rfl) q50)) :);
                                                            (@Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q51 q4) (@And.left _ _ n_trigger) q52 :)
                                                          have q56 := fun (q44 : ¬Tropic.Cmp q7 q11 q17 q15) => have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 6 q15 53254295 rfl rfl) q44 :);
                                                            have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 6))) q46 (Tropic.Pack.spot (Nat.pow 53254295 13))
                                                            (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q47 q48) :); (Tropic.Lin.finish q7 q19 true q17 true (Tropic.Pack.spot (Nat.pow 53254295 8)) (Tropic.spot_intro q7 q19 8 q17 53254295 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 13))
                                                                                                               (Tropic.Pack.spot (Nat.pow 53254295 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 6))))) (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 6))) (Tropic.Pack.spot (Nat.pow 53254295 13))))
                                                                                                               (Tropic.Lin.plus _ _ _ _ _ q45 _ q49) 0 (@Tropic.checked q7 q19 _ 53254295 rfl rfl) q54 :)
                                                          have q60 := fun (q57 : Tropic.Good q7 false false q17) => have q58 := (Tropic.Step.of_zero q7 q4 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q4 q17 127 rfl) q57) :);
                                                            (@Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q51 q4) (@And.left _ _ n_trigger) q58 :)
                                                          have q62 := fun (q43 : Tropic.Good q7 true true q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q60 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q15 q16 199 rfl)
                                                            (@Tropic.Step.sign_zero q7 q16 (@Tropic.Step.pow_even q7 q15 q16 100 rfl) q43))
                                                          have q64 := fun (q37 : ¬Tropic.Cmp q7 q11 q16 q2) => have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 5 q2 53254295 rfl rfl) q37 :);
                                                            have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 5))) q39 (Tropic.Pack.spot (Nat.pow 53254295 12))
                                                            (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q40 q41) :); (Tropic.Lin.finish q7 q19 true q16 true (Tropic.Pack.spot (Nat.pow 53254295 7)) (Tropic.spot_intro q7 q19 7 q16 53254295 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 12))
                                                                                                               (Tropic.Pack.spot (Nat.pow 53254295 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 5))))) (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 5))) (Tropic.Pack.spot (Nat.pow 53254295 12))))
                                                                                                               (Tropic.Lin.plus _ _ _ _ _ q38 _ q42) 0 (@Tropic.checked q7 q19 _ 53254295 rfl rfl) q62 :)
                                                          have q67 := fun (q65 : Tropic.Good q7 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q60 (@Iff.mp _ _
                                                            (@Tropic.Step.pow_zero_link q7 q15 q16 199 rfl) q65)
                                                          have q68 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q67
                                                          have q69 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q19 5 q2 53254295 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q14 53254295 rfl rfl) (Tropic.Step.cost_lb q7 q2) q68
                                                            (Tropic.Mag.rootMark q7 q11)
                                                          have q70 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q7 q19 _ (@Tropic.Mag.ofPow q7 q19 q15 _ (Tropic.spot_intro q7 q19 6 q15 53254295 rfl rfl) q16 _
                                                            (Tropic.spot_intro q7 q19 7 q16 53254295 rfl rfl) 200 rfl (@Tropic.Step.cmp_link q7 q11 q17 q15 (Classical.byContradiction q56) q60)))
                                                          have q73 := fun (q71 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q51 q4) (@And.left _ _ n_trigger)
                                                            (Tropic.Step.of_zero q7 q4 true q71)
                                                          have q74 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q19 2 q4 53254295 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q13 53254295 rfl rfl) _ rfl q73
                                                          have q75 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q74) 25
                                                          have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q70 1024) _ q75
                                                          have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q69 1024) _ q76
                                                          have q78 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 q11 _ (@Tropic.Mag.negUnit q7 q19 _ (@Tropic.Mag.ofPow q7 q19 q4 _
                                                            (Tropic.spot_intro q7 q19 2 q4 53254295 rfl rfl) q17 _ (Tropic.spot_intro q7 q19 8 q17 53254295 rfl rfl) 128 rfl q73))) 204800
                                                          have q79 := Tropic.Mag.strong _ _ q11 _ _ _ (Tropic.spot_intro q7 q19 0 q8 53254295 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q12 53254295 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                            (@And.right _ _ (@Q_large _))) q10
                                                          have q80 := Tropic.Mag.plus _ _ _ _ q78 _ (Tropic.Mag.times _ _ _ _ q79 24)
                                                          have q82 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 14 _ 53254295 rfl rfl) q12 _
                                                            (Tropic.spot_intro q7 q19 1 q12 53254295 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 3 q13 53254295 rfl rfl) (@Tropic.Op.subRow q7 q13 q12)))
                                                          have q84 := Tropic.spot_intro q7 q19 14 (Tropic.Op.sub q7 q13 q12) 53254295 rfl rfl
                                                          have q85 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q13 q12) (@And.right _ _ n_trigger))
                                                          have q88 := fun (q81 : ¬Tropic.Cmp q7 q11 q12 q13) => have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 3 q13 53254295 rfl rfl) q81 :);
                                                            have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 3))) q83 (Tropic.Pack.spot (Nat.pow 53254295 14))
                                                            (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q84 q85) :); (Tropic.Lin.finish q7 q19 true q12 true (Tropic.Pack.spot (Nat.pow 53254295 1)) (Tropic.spot_intro q7 q19 1 q12 53254295 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 14))
                                                                                                               (Tropic.Pack.spot (Nat.pow 53254295 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 3))))) (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 3))) (Tropic.Pack.spot (Nat.pow 53254295 14))))
                                                                                                               (Tropic.Lin.plus _ _ _ _ _ q82 _ q86) 0 (@Tropic.checked q7 q19 _ 53254295 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q51 q12)
                                                            (@And.left _ _ (@Q_large _))) :)
                                                          have q91 := fun (q89 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 q51 q12) (@And.left _ _ (@Q_large _))
                                                            (Tropic.Step.of_zero q7 q12 true q89)
                                                          have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q12 53254295 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q13 53254295 rfl rfl) (Classical.byContradiction q88) q91
                                                            (Tropic.Mag.rootMark q7 q11)
                                                          have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q92 25) _ (@Tropic.Mag.plus q7 q19 q11 _ (@Tropic.Mag.times q7 q19 q11 _ (@Tropic.Mag.weak q7 q19 q11 q11 q17 _
                                                            (Tropic.spot_intro q7 q19 8 q17 53254295 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 6 q15 53254295 rfl rfl) (Classical.byContradiction q56) q60
                                                            (Tropic.Mag.rootMark q7 q11)) 204800) _ (@Tropic.Mag.times q7 q19 q11 _ (@Tropic.Mag.weak q7 q19 q11 q11 q16 _ (Tropic.spot_intro q7 q19 7 q16 53254295 rfl rfl) q2 _
                                                            (Tropic.spot_intro q7 q19 5 q2 53254295 rfl rfl) (Classical.byContradiction q64) q67 (Tropic.Mag.rootMark q7 q11)) 1024))
                                                          have q95 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                          have q96 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 0))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53254295 0)) 25) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 53254295 4))) 1024)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 53254295 5)))) 1024) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53254295 6)) 200)
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 7))))) 1024) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53254295 2)) 1048576)
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 3)))) 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                            (Tropic.Pack.spot (Nat.pow 53254295 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 8))))) 204800) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 53254295 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 0)))) 24)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 53254295 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 1)))) 25) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 6))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 8)))) 204800) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 53254295 7)))) 1024)))))) 53254295 rfl rfl
                                                          have q98 := fun (q28 : Tropic.Cmp q7 q11 q14 q8) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q14 53254295 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q19 0 q8 53254295 rfl rfl) q28 q32 (Tropic.Mag.rootMark q7 q11) :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _
                                                            (Tropic.spot_intro q7 q19 4 q14 53254295 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q21 _ q33) (@Tropic.checked q7 q19 _ 53254295 rfl rfl) :); have q35 := (Tropic.Mag.marked _ _ _ _ _
                                                            (Tropic.spot_intro q7 q19 4 q14 53254295 rfl rfl) q34 :); have q36 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.times _ _ _ _ q35 1024) :); have q94 := (Tropic.Mag.plus _ _ _ _
                                                            (Tropic.Mag.plus _ _ _ _ q36 _ q77) _ (Tropic.Mag.plus _ _ _ _ q80 _ q93) :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 53254295 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q19 1 q12 53254295 rfl rfl) q95 q10 _ q94 q96 :); (Tropic.Mag.finish _ _ q97 :)
                                                          have q99 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q19 4 q14 53254295 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5 q2 53254295 rfl rfl) (Tropic.Step.cost_ub _ _ q98) q32
                                                            (Tropic.Mag.twoMark q7 q18)
                                                          have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q27 1023) _ (Tropic.Mag.times _ _ _ _ q99 1024)
                                                          have q101 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 q18 _ (@Tropic.Mag.ofPow q7 q19 q15 _ (Tropic.spot_intro q7 q19 6 q15 53254295 rfl rfl) q16 _
                                                            (Tropic.spot_intro q7 q19 7 q16 53254295 rfl rfl) 200 rfl (@Tropic.Step.cmp_link q7 q11 q17 q15 (Classical.byContradiction q56) q60))) 1024
                                                          have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q19 q18 _ (@Tropic.Mag.ofUnit q7 q19 q18 _ (@Tropic.Mag.negUnit q7 q19 _ q74)) 25) _ (@Tropic.Mag.times q7 q19 q18 _
                                                            (@Tropic.Mag.ofUnit q7 q19 q18 _ (@Tropic.Mag.ofPow q7 q19 q4 _ (Tropic.spot_intro q7 q19 2 q4 53254295 rfl rfl) q17 _
                                                            (Tropic.spot_intro q7 q19 8 q17 53254295 rfl rfl) 128 rfl q73)) 204800)
                                                          have q103 := Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.plus _ _ _ _ q101 _ q102)
                                                          have q104 := Tropic.spot_intro q7 q19 9 (Tropic.Step.cost q7 q18) 53254295 rfl rfl
                                                          have q105 := Tropic.Mag.marked _ _ _ _ _ q104 (Tropic.Mag.rootMark q7 q18)
                                                          have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 15 _ 53254295 rfl rfl) q12 _
                                                            (Tropic.spot_intro q7 q19 1 q12 53254295 rfl rfl) q18 _ (Tropic.spot_intro q7 q19 10 q18 53254295 rfl rfl) (@Tropic.Op.subRow q7 q18 q12))) _ (@Tropic.Lin.radd q7 q19 _ _ q84 q12 _
                                                            (Tropic.spot_intro q7 q19 1 q12 53254295 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 3 q13 53254295 rfl rfl) (@Tropic.Op.subRow q7 q13 q12))
                                                          have q110 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q18 q12)) (Tropic.Op.eqSub q7 q18 q12) (And.left (And.right (Ej_trigger 0)))
                                                          have q111 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q7 q19 15 _ 53254295 rfl rfl) (Tropic.Step.of_zero _ _ false q110)
                                                          have q112 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q13 q12) (@And.right _ _ n_trigger))
                                                          have q113 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53254295 15)) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 14)))
                                                            (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q84 q112)
                                                          have q117 := fun (q114 : Tropic.Good q7 true true q13) => have q115 := (Tropic.Step.of_zero q7 q4 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q4 q13 1048575 rfl)
                                                            (@Tropic.Step.sign_zero q7 q13 (@Tropic.Step.pow_even q7 q4 q13 524288 rfl) q114)) :);
                                                            (@Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q51 q4) (@And.left _ _ n_trigger) q115 :)
                                                          have q119 := fun (q106 : ¬Tropic.Promo q7 true q13 q18) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 10 q18 53254295 rfl rfl) q106 :);
                                                            have q109 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 10))) q108 :);
                                                            (Tropic.Lin.finish q7 q19 true q13 true (Tropic.Pack.spot (Nat.pow 53254295 3)) (Tropic.spot_intro q7 q19 3 q13 53254295 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 15)) (Tropic.Pack.spot (Nat.pow 53254295 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 53254295 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 14)) (Tropic.Pack.spot (Nat.pow 53254295 1)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 10)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 53254295 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 14))))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q113) 0
                                                               (@Tropic.checked q7 q19 _ 53254295 rfl rfl) q117 :)
                                                          have q120 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q119)
                                                          have q124 := fun (q121 : Tropic.Good q7 false false q13) => have q122 := (Tropic.Step.of_zero q7 q4 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q4 q13 1048575 rfl) q121) :);
                                                            (@Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q51 q4) (@And.left _ _ n_trigger) q122 :)
                                                          have q125 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q19 10 q18 53254295 rfl rfl) _ _ q104 (Tropic.Step.cost_lb q7 q18) (Tropic.Step.cmp_link _ q11 _ _ q120 q124)
                                                            (Tropic.Mag.twoMark q7 q18)
                                                          have q126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q105 25) _ (Tropic.Mag.times _ _ _ _ q125 25)
                                                          have q129 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q15 q17) N0_trigger)
                                                          have q135 := fun (q132 : Tropic.Good q7 true true q15) => have q133 := (Tropic.Step.sign_zero q7 q15 (trop_hnatCast N0) q132 :);
                                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q60 q133 :)
                                                          have q137 := fun (q127 : ¬Tropic.Cmp q7 q11 q15 q17) => have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 8 q17 53254295 rfl rfl) q127 :);
                                                            have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 8))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 13)))
                                                            (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q47 q129) :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q15 _ (@Tropic.Lin.radd q7 q19 _ _ q47 q17 _
                                                            (Tropic.spot_intro q7 q19 8 q17 53254295 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 6 q15 53254295 rfl rfl) (@Tropic.Op.subRow q7 q15 q17))) _ q130 :);
                                                            (Tropic.Lin.finish q7 q19 true q15 true (Tropic.Pack.spot (Nat.pow 53254295 6)) (Tropic.spot_intro q7 q19 6 q15 53254295 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 13)) (Tropic.Pack.spot (Nat.pow 53254295 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 6)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 13))))) q131 0
                                                               (@Tropic.checked q7 q19 _ 53254295 rfl rfl) q135 :)
                                                          have q138 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q60
                                                          have q139 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 6 q15 53254295 rfl rfl) _ _ (Tropic.spot_intro q7 q19 8 q17 53254295 rfl rfl) (Classical.byContradiction q137) q138
                                                            (Tropic.Mag.twoMark q7 q18)
                                                          have q142 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q16) ballast_trigger)
                                                          have q148 := fun (q145 : Tropic.Good q7 true true q2) => have q146 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast ballast) q145 :);
                                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q67 q146 :)
                                                          have q150 := fun (q140 : ¬Tropic.Cmp q7 q11 q2 q16) => have q141 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 7 q16 53254295 rfl rfl) q140 :);
                                                            have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 7))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 12)))
                                                            (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q40 q142) :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q2 _ (@Tropic.Lin.radd q7 q19 _ _ q40 q16 _
                                                            (Tropic.spot_intro q7 q19 7 q16 53254295 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 5 q2 53254295 rfl rfl) (@Tropic.Op.subRow q7 q2 q16))) _ q143 :);
                                                            (Tropic.Lin.finish q7 q19 true q2 true (Tropic.Pack.spot (Nat.pow 53254295 5)) (Tropic.spot_intro q7 q19 5 q2 53254295 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 12)) (Tropic.Pack.spot (Nat.pow 53254295 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 5)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 12))))) q144 0
                                                               (@Tropic.checked q7 q19 _ 53254295 rfl rfl) q148 :)
                                                          have q151 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 5 q2 53254295 rfl rfl) _ _ (Tropic.spot_intro q7 q19 7 q16 53254295 rfl rfl) (Classical.byContradiction q150) q68
                                                            (Tropic.Mag.twoMark q7 q18)
                                                          have q152 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q139 204800) _ (Tropic.Mag.times _ _ _ _ q151 1024)
                                                          have q153 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q19 q18 _ (@Tropic.Mag.weak q7 q19 q18 q11 q13 _ (Tropic.spot_intro q7 q19 3 q13 53254295 rfl rfl) q18 _
                                                            (Tropic.spot_intro q7 q19 10 q18 53254295 rfl rfl) q120 q124 (Tropic.Mag.twoMark q7 q18)) 25) _ q152
                                                          have q154 := Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.plus _ _ _ _ q126 _ q153)
                                                          have q155 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q14 53254295 rfl rfl) _ q154 (@Tropic.checked q7 q19 _ 53254295 rfl rfl)
                                                          have q157 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 0))))
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 11))))) 53254295 rfl rfl
                                                          have q159 := fun (q23 : Tropic.Cmp q7 q2 (Ej 1) q8) => have q156 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q7 q19 0 q8 53254295 rfl rfl) q23
                                                            (Tropic.Step.cmp_z _ _ _ _ q26) q155 :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 53254295 rfl rfl) _ _ q24 q26 q10 _ q156 q157 :);
                                                            (Tropic.Mag.finish _ _ q158 :)
                                                          have q160 := @Iff.mpr _ (¬Tropic.Cmp q7 q2 (Ej 1) q8) (Iff.refl (¬Grow q2 (Ej 1) 1)) q159
                                                          have q166 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 0))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 0))) 1048575) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 53254295 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 2)))) 1048576)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 53254295 2)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53254295 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53254295 3)) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 53254295 1))))))) 53254295 rfl rfl
                                                          have q168 := fun (q1 : ¬(Much q2 1 (Ej 1) ∧ Much 2 1 q4)) => have q162 := (fun (q22 : ¬Tropic.Cmp q7 q11 q4 q8) => have q161 := (@And.intro (Much q2 1 (Ej 1)) (Much 2 1 q4) q160
                                                            (@Iff.mpr _ _ (@Iff.refl _) q22) :); (q1 q161 :) :); have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q4 53254295 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q19 0 q8 53254295 rfl rfl) (Classical.byContradiction q162) q73 (Tropic.Mag.rootMark q7 q11) :); have q164 := (Tropic.Mag.plus _ _ _ _
                                                            (Tropic.Mag.times _ _ _ _ q21 1048575) _ (Tropic.Mag.times _ _ _ _ q163 1048576) :); have q165 := (Tropic.Mag.plus _ _ _ _ q164 _ (@Tropic.Mag.plus q7 q19 q11 _
                                                            (Tropic.Mag.ofUnit _ _ q11 _ q74) _ q92) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q8 53254295 rfl rfl) _ _
                                                            (Tropic.spot_intro q7 q19 1 q12 53254295 rfl rfl) q95 q10 _ q165 q166 :); (Tropic.Mag.finish _ _ q167 :)
                                                          exact Classical.byContradiction q168)

end OAI.NumberTheory.EllipticRank.Geo
