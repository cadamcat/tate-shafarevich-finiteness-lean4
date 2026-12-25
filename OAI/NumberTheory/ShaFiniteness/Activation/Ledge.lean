-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Offset
public import OAI.NumberTheory.ShaFiniteness.Direct.Metric
public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI

/-!
# High-order floor for the long (Fekete) jets

For path comparison we need a floor on the score, supported at
high Fekete jet orders. We may clip the floor from below: this is
convenient geometrically, and harmless for the total-degree
property since we also have triangularity on probe jets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA EC Param Stage OAI.NumberTheory.HeckeWeil.AR

section
variable (N : ℕ)

def ledge : Option (Fin N) → ℝ
  | none => -C0
  | some i => max (-C0) (C0 + tilt N i)

lemma ledge_bounds (a) : -C0 ≤ ledge N a ∧ ledge N a ≤ C0 := by
  cases a with
  | none => exact ⟨le_rfl, by rw [ledge]; (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := HeckeWeil.Money.NormLemma.qp_pos 99999999999999999999 0
                                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                           have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                           have q5 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                           have q6 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                           have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q4 (HeckeWeil.Money.NormLemma.tr _ _ _ q5 q6)
                                           have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q7
                                           have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q8
                                           have q10 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                           have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q9 q10)
                                           have q12 := HeckeWeil.Money.Translate.r_le (-C0) C0 _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q11) q11
                                           have q16 := fun (q1 : ¬-C0 ≤ C0) => have q13 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q12 q1) :); have q14 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.relax _ _ q2)
                                             (HeckeWeil.Money.relax _ _ q13) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.negGt _ q2) q14 :)
                                           exact Classical.byContradiction q16)⟩
  | some i => exact ⟨le_max_left .., max_le (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := HeckeWeil.Money.NormLemma.qp_pos 99999999999999999999 0
                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                 have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                 have q5 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                 have q6 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                 have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q4 (HeckeWeil.Money.NormLemma.tr _ _ _ q5 q6)
                                                 have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q7
                                                 have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q8
                                                 have q10 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                 have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q9 q10)
                                                 have q12 := HeckeWeil.Money.Translate.r_le (-C0) C0 _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q11) q11
                                                 have q16 := fun (q1 : ¬-C0 ≤ C0) => have q13 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q12 q1) :); have q14 := (HeckeWeil.Money.stepLL _ _ _
                                                   (HeckeWeil.Money.relax _ _ q2) (HeckeWeil.Money.relax _ _ q13) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.negGt _ q2) q14 :)
                                                 exact Classical.byContradiction q16)) (by linarith [tilt_nonpos i])⟩

def skid := 2 * (r0 / N)

variable [NeZero N] {j k : ℕ}

omit [NeZero N] in
lemma skid_nonneg : 0 ≤ skid N := by
  unfold skid r0 C0; positivity

def ledgeBin (k : ℕ) (i : Fin j) : Option (Fin N) :=
  if h : j - i.val < k then some (bucketStd N k ⟨_, h⟩) else none

private lemma grade_approx (i : Fin j) (p : Fin k) :
    let a := C0 - r0 * (↑(j - i.val + p.val : ℕ) / k)
    let b := tilt N (bucketStd N k p)
    a ≤ ledge N (ledgeBin N k i) + b ∧
      ledge N (ledgeBin N k i) + b ≤ max (-C0 + b) (a + skid N) := by
  have hb := bucketStd_tilt_bounds N p
  rw [mul_div_assoc] at hb
  dsimp only
  rw [Nat.cast_add, ledgeBin, add_div]
  split
  · rename_i h
    rw [ledge, ← max_add_add_right]
    have hi := bucketStd_tilt_bounds N (⟨_, h⟩ : Fin k)
    dsimp at hi
    rw [mul_div_assoc] at hi
    refine ⟨le_max_of_le_right ?_, max_le_max_left _ ?_⟩
    · linarith
    · unfold skid; linarith
  · rename_i h
    have hi : r0 ≤ r0 * (↑(j - i.val : ℕ) / k) :=
      le_mul_of_one_le_right (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have q3 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                  have q4 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                  have q5 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                  have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ q3 (HeckeWeil.Money.NormLemma.tr _ _ _ q4 q5)
                                  have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q6
                                  have q8 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q7
                                  have q9 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                  have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q8 q9)
                                  have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q10
                                  have q12 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                                  have q13 := HeckeWeil.Money.Translate.r_le _ r0 _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                                  have q15 := HeckeWeil.Money.NormLemma.qp_pos 6399999999999999999999 0
                                  have q17 := fun (q1 : ¬0 ≤ r0) => have q14 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q13 q1) :); (HeckeWeil.Money.badPair _ _ q14 (HeckeWeil.Money.relax _ _ q15) :)
                                  exact Classical.byContradiction q17))
        ((one_le_div (by exact_mod_cast Fin.pos p : 0 < (k : ℝ))).mpr (by
          exact_mod_cast le_of_not_gt h))
    rw [ledge]
    exact ⟨by linarith only [hb.1, hi, show 2*C0 ≤ r0 from by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               have q3 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 1
                                                                 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1
                                                                 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)))
                                                                 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                               have q4 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.qVal 6399999999999999999999 0)
                                                               have q5 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 6400000000000000000000 _ _ _ (@HeckeWeil.Money.payLeft 6400000000000000000000 _ _ _ _
                                                                 (@HeckeWeil.Money.payLeaf 0 6400000000000000000000 _))) q3 q4
                                                               have q6 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 2
                                                                 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1
                                                                 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)))
                                                                 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                               have q7 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.qVal 199999999999999999999 0)
                                                               have q8 := HeckeWeil.Money.payLe _ _ _ _ _ _ q6 (@HeckeWeil.Money.payScale 1 200000000000000000000 _ _ _ (@HeckeWeil.Money.payLeft 200000000000000000000 _ _ _ _
                                                                 (@HeckeWeil.Money.payLeaf 0 200000000000000000000 _))) q7
                                                               have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                               have q10 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                               have q11 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                               have q12 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                               have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ q10 (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                                                               have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q13
                                                               have q15 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q14
                                                               have q16 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                               have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q15 q16)
                                                               have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q17
                                                               have q19 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                                               have q20 := HeckeWeil.Money.Translate.r_le (2 * C0) r0 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q18 q19) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 63) q17)
                                                                 (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
                                                               have q22 := HeckeWeil.Money.payLeaf 1 1 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)
                                                               have q23 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) _ q22
                                                               have q24 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6400000000000000000000 1) _ q23
                                                               have q25 := HeckeWeil.Money.payLeaf 0 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
                                                               have q26 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) _ q25
                                                               have q27 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6400000000000000000000 1) _ q26
                                                               have q30 := fun (q1 : ¬2 * C0 ≤ r0) => have q21 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q20 q1) :); have q28 := (HeckeWeil.Money.stepTT _ _ _
                                                                 (@HeckeWeil.Money.payLt 6199999999999999999999 _ _ _ _ _ (@HeckeWeil.Money.payZero 6200000000000000000000 _) (@HeckeWeil.Money.payLeft 6200000000000000000000 _ _ _ _
                                                                 (@HeckeWeil.Money.payLeaf 200000000000000000000 6200000000000000000000 _)) HeckeWeil.Money.DB.onePos) (HeckeWeil.Money.payLt _ _ _ _ _ _ q24 q27 q21) :);
                                                                 have q29 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q5 q8) q28 :); (HeckeWeil.Money.crash _ q29 :)
                                                               exact Classical.byContradiction q30)], le_max_left ..⟩


private lemma total_bound (i i' : Fin j) (p p' : Fin k) (hp : p'.val ≤ p.val)
    (h : i.val + p'.val ≤ i'.val + p.val) :
    ledge N (ledgeBin N k i) + tilt N (bucketStd N k p) ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  refine (grade_approx N i p).2.trans (max_le ?_ (add_le_add_left ?_ _))
  · exact (add_le_add (ledge_bounds N _).1
      (tilt_strictAnti.antitone (bucketStd_mono hp))).trans (le_add_of_nonneg_right (skid_nonneg N))
  · refine le_trans ?_ (grade_approx N i' p').1
    have : 0 ≤ r0 := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                         have q3 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                         have q4 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                         have q5 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                         have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ q3 (HeckeWeil.Money.NormLemma.tr _ _ _ q4 q5)
                         have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q6
                         have q8 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q7
                         have q9 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                         have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q8 q9)
                         have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q10
                         have q12 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                         have q13 := HeckeWeil.Money.Translate.r_le _ r0 _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                         have q15 := HeckeWeil.Money.NormLemma.qp_pos 6399999999999999999999 0
                         have q17 := fun (q1 : ¬0 ≤ r0) => have q14 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q13 q1) :); (HeckeWeil.Money.badPair _ _ q14 (HeckeWeil.Money.relax _ _ q15) :)
                         exact Classical.byContradiction q17)
    gcongr C0 - r0 * (?_ / _)
    exact_mod_cast show j - i'.val + p'.val ≤ j - i.val + p.val by omega

private lemma overflow_bound (i' : Fin j) (p p' : Fin k)
    (h : j + p'.val ≤ i'.val + p.val) :
    tilt N (bucketStd N k p) + C0 ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  have e := (bucketStd_tilt_bounds N p).2
  rw [mul_div_assoc] at e
  refine le_trans ?_ (add_le_add_left (grade_approx N i' p').1 _)
  have : 0 ≤ r0 := by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                       have q3 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                       have q4 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                       have q5 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                       have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ q3 (HeckeWeil.Money.NormLemma.tr _ _ _ q4 q5)
                       have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q6
                       have q8 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q7
                       have q9 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                       have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q8 q9)
                       have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q10
                       have q12 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                       have q13 := HeckeWeil.Money.Translate.r_le _ r0 _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                       have q15 := HeckeWeil.Money.NormLemma.qp_pos 6399999999999999999999 0
                       have q17 := fun (q1 : ¬0 ≤ r0) => have q14 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q13 q1) :); (HeckeWeil.Money.badPair _ _ q14 (HeckeWeil.Money.relax _ _ q15) :)
                       exact Classical.byContradiction q17)
  have : r0 * (↑(j - i'.val + p'.val : ℕ) / k) ≤ r0 * (p.val / k) := by gcongr; omega
  unfold skid; linarith [show 0 ≤ r0 / (N : ℝ) by positivity]

section

variable [FlagTheory.{1}] {D : Script} {S : Square D}
    (t : Tape S) [t.Register] {α β : Type} [Fintype α] [Fintype β]

private lemma offset_eq {b : D.S ⟶ᵢ fixed α} {c : D.S ⟶ᵢ fixed β}
    {s : α → ℝ} {r : β → ℝ} (h : ∀ x : D.S, (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → α)) × (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% ρ.1).1).2) → β)) (fun ρ => s
      ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) = r ((delta% ρ.2) (delta% (delta% ρ.1).2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → α)) × (delta% (delta% ρ.1).2)) (fun ρ =>
      (delta% (delta% (delta% ρ.1).1).2) → β) (Arr D.S (fixed β)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → α)) (fun ρ => (delta% (delta% ρ.1).2)) D.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      (delta% ρ.2) → α) (Arr D.S (fixed α)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.5)) b) x) c))) :
    t.offset b s = t.offset c r := by
  refine dist_le_zero.mp (t.dist_offset_le le_rfl ?_)
  (suffices q0 : ∀ (capture : Type) {b : capture → α} {c : capture → β}, (∀ (x : capture), s (b x) = r (c x)) → ∀ (x : capture), |s (b x) - r (c x)| ≤ 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed α) _ (fun i => α) q4 (@Transfer.tr_std q1 Type α) :); have q6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q46 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → α) (q9 : Rep q7.stage b q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed β) _ (fun i =>
        β) q10 (@Transfer.tr_std q7.stage Type β) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q44 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → β)
        (q15 : Rep q13.stage c q14) => have q25 := (fun (q16 : Obj.El D.S) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → α) (Arr D.S (fixed α)) _ b _ (fun i => q8 (q13.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q9 q13) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) D.S _ q16 _ q18 q21 q19 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → β) (Arr D.S (fixed β)) _ c _ (fun i => q14 (q17.run i)) q22 (Rep.reidx q15 q17) :); (Transfer.Prog.tr_readProp _ (fun ρ => s (ρ.1.1.2 ρ.1.2) = r
        (ρ.2 ρ.1.2)) _ _ q23 :) :); have q26 := (Transfer.tr_all _ _ (fun x => Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → α)) × ρ.1.2) × (ρ.1.1.2 → β)) (fun ρ => s (ρ.1.1.2 ρ.1.2) = r (ρ.2 ρ.1.2))
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → α)) × ρ.1.2) (fun ρ => ρ.1.1.2 → β) (Arr D.S (fixed β)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → α)) (fun ρ => ρ.1.2) D.S (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → α) (Arr D.S (fixed α)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) b) x) c)) (fun i x => s (q8 (q13.run i) x) = r (q14 i x)) (Rep.reidx
        (Rep.reidx q3 q7) q13) q25 :); have q43 := (fun (q27 : Reidx q13.stage) (q28 : ∀ (i : ShelfModel.Sample) (x : q2 (q7.run (q13.run (q27.run i)))), s (q8 (q13.run (q27.run i)) x) = r (q14 (q27.run i) x)) => have q39 := (fun
        (q29 : Obj.El D.S) (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q27.run (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q27) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q13.run (q27.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → α) (Arr D.S (fixed α)) _ b _ (fun i => q8 (q13.run (q27.run (q30.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q27) q30) :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) D.S _ q29 _ q31 q35 q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → β) (Arr D.S (fixed β)) _ c _ (fun i => q14 (q27.run (q30.run i))) q36 (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c q14 q15 q27) q30) :); (Transfer.Prog.tr_readProp _ (fun ρ => |s (ρ.1.1.2 ρ.1.2) - r (ρ.2 ρ.1.2)| ≤ 0) _ _ q37 :) :); have q40 := (@Transfer.tr_all q27.stage D.S (fun i => q2 (q7.run (q13.run (q27.run i))))
        (fun x => Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → α)) × ρ.1.2) × (ρ.1.1.2 → β)) (fun ρ => |s (ρ.1.1.2 ρ.1.2) - r (ρ.2 ρ.1.2)| ≤ 0) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → α)) × ρ.1.2) (fun ρ => ρ.1.1.2 → β) (Arr D.S (fixed β)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → α)) (fun ρ => ρ.1.2) D.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => ρ.2 → α) (Arr D.S (fixed α)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) b) x) c)) (fun i x => |s (q8 (q13.run (q27.run i)) x) - r (q14 (q27.run i) x)| ≤ 0) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q7) q13) q27) q39 :); have q42 := (Transfer.finish _ _ q40 (fun (q41 : ShelfModel.Sample) => q0 _ (q28 q41)) :); (Transfer.doneBase q27.stage _ q42 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q43 :) :);
        (Transfer.discharge _ _ (Arr D.S (fixed β)) _ _ q12 q44 :) :); (Transfer.discharge _ _ (Arr D.S (fixed α)) _ _ q6 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q48 :)
      exact Transfer.doneClose _ _ q50); clear b c h; intro capture b c h)
  intro x
  rw [h, sub_self, abs_zero]

private lemma offset_add (b : D.S ⟶ᵢ fixed α) (s r : α → ℝ) :
    cadd (t.offset b s) (t.offset b r) = t.offset b (fun i => s i + r i) := by
  let B := t.blocks b
  refine ((B.fits_flag s).cadd (B.fits_flag r)).ext_restr (B.fits_flag _) (fun i => ?_)
  erw [(B.fits_flag s).restr_cadd (B.fits_flag r), B.restr_flag, B.restr_flag, B.restr_flag]
  rw [cadd_anchor, anchor, shift_shift]; rfl

end

end

open Pas

def ledgeBins (N : ℕ) [NeZero N] (j k : ℕˢ) :
    HFin j ⟶ᵢ fixed (Option (Fin N)) :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → Option (Fin N)) (fun ρ => ledgeBin N (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (Arr (HFin j) (fixed (Option (Fin N)))) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ j _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed (Option (Fin N))) _ (fun i => Option (Fin N)) q9 (@Transfer.tr_std q1 Type (Option (Fin N))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :);
         have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Option (Fin N)) (fun ρ => ledgeBin N ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (Arr (HFin j) (fixed (Option (Fin N)))) (fun i => ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
       exact Transfer.doneClose _ _ q17))

def pairBins {S : NSA.Obj.{0}} {α β : Type}
    (b : S ⟶ᵢ fixed α) (c : S ⟶ᵢ fixed β) : S ⟶ᵢ fixed (α × β) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → α)) × ((delta% (delta% ρ.1).2) → β)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → α × β) (fun ρ x => ((delta% (delta% ρ.1).2) x, (delta% ρ.2) x))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → α)) (fun ρ => (delta% (delta% ρ.1).2) → β) (Arr S (fixed β)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → α) (Arr S (fixed α))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) c) (Arr S (fixed (α × β))) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed α) _ (fun i => α) q4 (@Transfer.tr_std q1 Type α) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q24 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → α) (q9 : Rep q7.stage b q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed β) _ (fun i => β) q10
         (@Transfer.tr_std q7.stage Type β) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → β)
         (q15 : Rep q13.stage c q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
         (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → α) (Arr S (fixed α)) _ b _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → β)
         (Arr S (fixed β)) _ c _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (α × β)) _ (fun i => α × β) q16 (@Transfer.tr_std q13.stage Type (α × β)) :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → α)) × (ρ.1.2 → β)) (fun ρ => ρ.1.1.2 → α × β) (fun ρ x =>
         (ρ.1.2 x, ρ.2 x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → α)) (fun ρ => ρ.1.2 → β) (Arr S (fixed β)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → α) (Arr S (fixed α))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) c) (Arr S (fixed (α × β))) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8 (q13.run i)⟩, q14 i⟩) q18 q20 :);
         (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _ (Arr S (fixed β)) _ _ q12 q22 :) :); (Transfer.discharge _ _ (Arr S (fixed α)) _ _ q6 q24 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
       exact Transfer.doneClose _ _ q28))

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}

namespace Workshop

variable [FlagTheory.{1}] (W : Workshop D s)
    {S : Square D.script} (t : Tape S) [t.Register] (N : ℕ) [NeZero N]

def bins : D.S ⟶ᵢ fixed (Option (Fin N)) :=
  icomp (ledgeBins N _ (u.k D.n s)) (hpGet W.fl)

def shelf : F t.Cut := t.offset (W.bins N) (ledge N)

lemma shelf_cap : InCap (-C0) C0 (W.shelf t N) :=
  (t.blocks (W.bins N)).mix_cap fun i =>
    ⟨anchor_mono (ledge_bounds N i).1, anchor_mono (ledge_bounds N i).2⟩

def rail := cadd (W.shelf t N) (W.offset t N)

lemma rail_eq : W.rail t N =
    t.offset (pairBins (W.bins N) (W.label N)) (fun i => ledge N i.1 + tilt N i.2) := by
  rw [rail, shelf, offset, ← offset_add t (pairBins (W.bins N) (W.label N))
     (fun i => ledge N i.1) (fun i => tilt N i.2)]
  congr 1 <;> apply offset_eq
  all_goals
    generalize W.bins N = b
    generalize W.label N = c
    (first
     | (suffices q0 : ∀ (capture : Type) (b : capture → Option (Fin N)) (c : capture → Fin N) (x : capture), ledge N (b x) = ledge N ((fun x => (b x, c x)) x).1 from (by
           set_option backward.isDefEq.respectTransparency false in
           let q4 := GermKit.U.standard Type
           let q5 := D.S
           let q19 := (ActData.script D).S
           let q24 := Arr q19 (fixed (Option (Fin N)))
           let q42 := Arr q19 (fixed (Fin N))
           let q49 := Arr q19 (fixed (Option (Fin N) × Fin N))
           have q55 := fun (q27 : ShelfModel.Stage) => have q53 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q27 q19 q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ q28
             (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Option (Fin N))) _ (fun i => Option (Fin N)) q30 (@Transfer.tr_std q27 Type (Option (Fin N))) :);
             have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q52 := (fun (q33 : Reidx q27) (q34 : (i : ShelfModel.Sample) → q28 (q33.run i) → Option (Fin N)) (q35 : Rep q33.stage b q34) =>
             have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q28 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q29 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed
             (Fin N)) _ (fun i => Fin N) q36 (@Transfer.tr_std q33.stage Type (Fin N)) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q51 := (fun (q39 : Reidx q33.stage)
             (q40 : (i : ShelfModel.Sample) → q28 (q33.run (q39.run i)) → Fin N) (q41 : Rep q39.stage c q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q28 (q33.run (q39.run i)))
             (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q29 q33) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Option (Fin N)) q24 _ b _ (fun i => q34 (q39.run i)) q43 (Rep.reidx q35 q39) :);
             have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin N) q42 _ c _ q40 q44 q41 :); have q46 := (@Transfer.tr_std q39.stage Type (Option (Fin N) × Fin N) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
             (fixed (Option (Fin N) × Fin N)) _ (fun i => Option (Fin N) × Fin N) q43 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q50 := (@Transfer.Prog.fits q39.stage
             ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × (ρ.1.2 → Fin N)) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) (fun ρ x => (ρ.1.2 x, ρ.2 x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option
             (Fin N))) (fun ρ => ρ.1.2 → Fin N) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) q24 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q19) b) c) q49 (fun i =>
             ⟨⟨⟨PUnit.unit, q28 (q33.run (q39.run i))⟩, q34 (q39.run i)⟩, q40 i⟩) q45 q48 :); (Transfer.doneBase q39.stage _ q50 :) :); (Transfer.discharge _ _ q42 _ _ q38 q51 :) :); (Transfer.discharge _ _ q24 _ _ q32 q52 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q53 :)
           have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
             have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Option (Fin N))) _ (fun i => Option (Fin N)) q6 (@Transfer.tr_std q1 Type (Option (Fin N))) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
             ρ.1.2 → ρ.2) _ _ q7 :); have q70 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Option (Fin N)) (q11 : Rep q9.stage b q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
             (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin N)) _ (fun i => Fin N) q12 (@Transfer.tr_std q9.stage Type
             (Fin N)) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q68 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → Fin N) (q17 : Rep q15.stage c q16) =>
             have q62 := (fun (q18 : Obj.El q19) (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run (q20.run i)))) (q22 : Rep q20.stage q18 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
             ((ActData.script D).S) _ (fun i => q2 (q9.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Option
             (Fin N)) q24 _ b _ (fun i => q10 (q15.run (q20.run i))) q23 (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b q10 q11 q15) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q19 _ q18 _ q21 q25 q22 :);
             have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q2 (q9.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q20) :);
             have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Option (Fin N)) q24 _ b _ (fun i => q10 (q15.run (q20.run i))) q56 (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b q10 q11 q15) q20) :);
             have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin N) q42 _ c _ (fun i => q16 (q20.run i)) q57 (Rep.reidx q17 q20) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q58 :);
             have q60 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × ρ.1.2) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) q49 (Transfer.Prog.push
             ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) q24 (Transfer.Prog.push PUnit.{1} (fun ρ =>
             Type) q4 Transfer.Prog.empty q19) b) q18) (pairBins b c) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q20.run i)))⟩, q10 (q15.run (q20.run i))⟩, q21 i⟩) (fun i x => (q10 (q15.run (q20.run i)) x, q16 (q20.run i) x)) q26 q59 :);
             (Transfer.Prog.tr_readProp _ (fun ρ => ledge N (ρ.1.1.2 ρ.1.2) = ledge N (ρ.2 ρ.1.2).1) _ _ q60 :) :); have q63 := (@Transfer.tr_all q15.stage q19 (fun i => q2 (q9.run (q15.run i))) (fun x => Transfer.Prog.readProp
             ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × ρ.1.2) × (ρ.1.1.2 → Option (Fin N) × Fin N)) (fun ρ => ledge N (ρ.1.1.2 ρ.1.2) = ledge N (ρ.2 ρ.1.2).1) (Transfer.Prog.push
             ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × ρ.1.2) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) q49 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2) q19
             (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) q24 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q19) b) x) (pairBins b c))) (fun i x => ledge N (q10 (q15.run i) x) = ledge N
             (q10 (q15.run i) x, q16 i x).1) (Rep.reidx (Rep.reidx q3 q9) q15) q62 :); have q66 := (fun (q64 : ShelfModel.Sample) => q0 (q2 (q9.run (q15.run q64))) (q10 (q15.run q64)) (q16 q64) :); (Transfer.doneBase q15.stage _
             (Transfer.finish _ _ q63 q66) :) :); (Transfer.discharge _ _ (Arr q5 (fixed (Fin N))) _ _ q14 q68 :) :); (Transfer.discharge _ _ (Arr q5 (fixed (Option (Fin N)))) _ _ q8 q70 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :)
           exact Transfer.doneClose _ _ q74); clear b c; intro capture b c)
     | (suffices q0 : ∀ (capture : Type) (c : capture → Fin N) (b : capture → Option (Fin N)) (x : capture), tilt N (c x) = tilt N ((fun x => (b x, c x)) x).2 from (by
           set_option backward.isDefEq.respectTransparency false in
           let q4 := GermKit.U.standard Type
           let q5 := D.S
           let q19 := (ActData.script D).S
           let q24 := Arr q19 (fixed (Fin N))
           let q36 := Arr q19 (fixed (Option (Fin N)))
           let q49 := Arr q19 (fixed (Option (Fin N) × Fin N))
           have q55 := fun (q27 : ShelfModel.Stage) => have q53 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q27 q19 q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ q28
             (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Option (Fin N))) _ (fun i => Option (Fin N)) q30 (@Transfer.tr_std q27 Type (Option (Fin N))) :);
             have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q52 := (fun (q33 : Reidx q27) (q34 : (i : ShelfModel.Sample) → q28 (q33.run i) → Option (Fin N)) (q35 : Rep q33.stage b q34) =>
             have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q28 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q29 q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed
             (Fin N)) _ (fun i => Fin N) q37 (@Transfer.tr_std q33.stage Type (Fin N)) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q51 := (fun (q40 : Reidx q33.stage)
             (q41 : (i : ShelfModel.Sample) → q28 (q33.run (q40.run i)) → Fin N) (q42 : Rep q40.stage c q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q28 (q33.run (q40.run i)))
             (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx q29 q33) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Option (Fin N)) q36 _ b _ (fun i => q34 (q40.run i)) q43 (Rep.reidx q35 q40) :);
             have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin N) q24 _ c _ q41 q44 q42 :); have q46 := (@Transfer.tr_std q40.stage Type (Option (Fin N) × Fin N) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
             (fixed (Option (Fin N) × Fin N)) _ (fun i => Option (Fin N) × Fin N) q43 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q50 := (@Transfer.Prog.fits q40.stage
             ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × (ρ.1.2 → Fin N)) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) (fun ρ x => (ρ.1.2 x, ρ.2 x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option
             (Fin N))) (fun ρ => ρ.1.2 → Fin N) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q19) b) c) q49 (fun i =>
             ⟨⟨⟨PUnit.unit, q28 (q33.run (q40.run i))⟩, q34 (q40.run i)⟩, q41 i⟩) q45 q48 :); (Transfer.doneBase q40.stage _ q50 :) :); (Transfer.discharge _ _ q24 _ _ q39 q51 :) :); (Transfer.discharge _ _ q36 _ _ q32 q52 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q53 :)
           have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
             have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Fin N)) _ (fun i => Fin N) q6 (@Transfer.tr_std q1 Type (Fin N)) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
             have q67 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Fin N) (q11 : Rep q9.stage c q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q9.run i))
             (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Option (Fin N))) _ (fun i => Option (Fin N)) q12 (@Transfer.tr_std q9.stage Type (Option
             (Fin N))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q65 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → Option (Fin N))
             (q17 : Rep q15.stage b q16) => have q59 := (fun (q18 : Obj.El q19) (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run (q20.run i)))) (q22 : Rep q20.stage q18 q21) =>
             have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ ((ActData.script D).S) _ (fun i => q2 (q9.run (q15.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q20) :);
             have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Fin N) q24 _ c _ (fun i => q10 (q15.run (q20.run i))) q23 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q10 q11 q15) q20) :); have q26 := (Transfer.Prog.models_push _
             (fun ρ => ρ.1.2) q19 _ q18 _ q21 q25 q22 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ (@Transfer.Prog.models_push _ _ _ q24 _ c _ _ (@Transfer.Prog.models_push _ _ _ q36 _ b _ _
             (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q19 _ _ (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q20)) (@Rep.reidx _ _ _ b q16 q17 q20)) (@Rep.reidx _ _ _ c _
             (@Rep.reidx _ _ _ c q10 q11 q15) q20)) :); have q57 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) × ρ.1.2) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) q49 (Transfer.Prog.push
             ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) (fun ρ => ρ.1.2) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) q24 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q19) c) q18)
             (pairBins b c) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q20.run i)))⟩, q10 (q15.run (q20.run i))⟩, q21 i⟩) (fun i x => (q16 (q20.run i) x, q10 (q15.run (q20.run i)) x)) q26 q56 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
             tilt N (ρ.1.1.2 ρ.1.2) = tilt N (ρ.2 ρ.1.2).2) _ _ q57 :) :); have q60 := (@Transfer.tr_all q15.stage q19 (fun i => q2 (q9.run (q15.run i))) (fun x => Transfer.Prog.readProp
             ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) × ρ.1.2) × (ρ.1.1.2 → Option (Fin N) × Fin N)) (fun ρ => tilt N (ρ.1.1.2 ρ.1.2) = tilt N (ρ.2 ρ.1.2).2) (Transfer.Prog.push
             ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) × ρ.1.2) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) q49 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) (fun ρ => ρ.1.2) q19 (Transfer.Prog.push
             ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) q24 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q19) c) x) (pairBins b c))) (fun i x => tilt N (q10 (q15.run i) x) = tilt N (q16 i x, q10
             (q15.run i) x).2) (Rep.reidx (Rep.reidx q3 q9) q15) q59 :); have q63 := (fun (q61 : ShelfModel.Sample) => q0 (q2 (q9.run (q15.run q61))) (q10 (q15.run q61)) (q16 q61) :); (Transfer.doneBase q15.stage _
             (Transfer.finish _ _ q60 q63) :) :); (Transfer.discharge _ _ (Arr q5 (fixed (Option (Fin N)))) _ _ q14 q65 :) :); (Transfer.discharge _ _ (Arr q5 (fixed (Fin N))) _ _ q8 q67 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q69 :)
           exact Transfer.doneClose _ _ q71); clear b c; intro capture c b))
    intro; rfl

variable {W} {f : D.script.R}

lemma send_rail (hf : f.Rat D.n) (ht : Tri W f) (hh : Total W f) (a : ℝ) :
    (t.act f).map (cut (W.rail t N) a) ≤ cut (W.rail t N) (a - skid N) := by
  rw [rail_eq]
  unfold Tape.offset
  rw [Blocks.cut_flag, Blocks.cut_flag]
  refine t.specAction.map_blocks_mask hf fun x y g he => ?_
  have h := hh x y g he
  have k := ht x y g he
  unfold bins label
  generalize W.fl = p at h ⊢
  generalize W.probe = q at h k ⊢
  revert h k
  (suffices qqq0 : ∀ (capture : ℕ) (capture_1 : Type) (p : Port capture_1 (Fin (upDy (Nat.cast capture * jScale u s none)))) (y : capture_1) (q : Port capture_1 (Fin (upDy (Nat.cast capture * (s * L u ^ 2)))))
     (x : capture_1), (p.get y).val + (q.get x).val ≤ (p.get x).val + (q.get y).val → (q.get x).val ≤ (q.get y).val → (fun x => ((ledgeBin N (upDy (Nat.cast capture * (s * L u ^ 2))) ∘ p.get) x, (bucketStd N (upDy
     (Nat.cast capture * (s * L u ^ 2))) ∘ q.get) x)) y ∈ {i | a ≤ ledge N i.1 + tilt N i.2} → (fun x => ((ledgeBin N (upDy (Nat.cast capture * (s * L u ^ 2))) ∘ p.get) x, (bucketStd N (upDy
     (Nat.cast capture * (s * L u ^ 2))) ∘ q.get) x)) x ∈ {i | a - skid N ≤ ledge N i.1 + tilt N i.2} from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      let qq4 := D.n
      let qq7 := GermKit.U.standard Type
      let qq8 := D.S
      let qq12 := j u qq4 s none
      let qq15 := HFin qq12
      let qq21 := HP qq8 qq15
      let qq25 := (ActData.script D).S
      let qq29 := k u qq4 s
      let qq32 := Probe u qq4 s
      let qq38 := HP qq8 qq32
      let qq43 := hval (ieval (hpGet p) y)
      let qq44 := hval (ieval (hpGet q) x)
      let qq53 := Arr qq8 qq15
      let qq67 := HFin qq29
      let qq73 := hval (ieval (hpGet p) x)
      let qq74 := hval (ieval (hpGet q) y)
      let qq91 := fixed (Option (Fin N))
      let qq97 := Arr qq25 qq91
      let qq98 := ledgeBins N qq12 qq29
      let qq99 := icomp qq98 (hpGet p)
      let qq106 := Arr qq25 (fixed (Fin N))
      let qq107 := bucket N qq29
      let qq108 := icomp qq107 (hpGet q)
      let qq112 := Arr qq25 (fixed (Option (Fin N) × Fin N))
      have qq121 := fun (qq87 : ShelfModel.Stage) => have qq119 := (fun (qq88 : ShelfModel.Sample → Type) (qq89 : Rep qq87 qq25 qq88) => have qq90 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq25 _ qq88
        (@Transfer.Prog.models_empty qq87) qq89 :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq91 _ (fun i => Option (Fin N)) qq90 (@Transfer.tr_std qq87 Type (Option (Fin N))) :);
        have qq93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq92 :); have qq118 := (fun (qq94 : Reidx qq87) (qq95 : (i : ShelfModel.Sample) → qq88 (qq94.run i) → Option (Fin N)) (qq96 : Rep qq94.stage qq99 qq95) =>
        have qq100 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq25 _ (fun i => qq88 (qq94.run i)) (@Transfer.Prog.models_empty qq94.stage) (Rep.reidx qq89 qq94) :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _
        (fixed (Fin N)) _ (fun i => Fin N) qq100 (@Transfer.tr_std qq94.stage Type (Fin N)) :); have qq102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq101 :); have qq117 := (fun (qq103 : Reidx qq94.stage)
        (qq104 : (i : ShelfModel.Sample) → qq88 (qq94.run (qq103.run i)) → Fin N) (qq105 : Rep qq103.stage qq108 qq104) => have qq109 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq25 _ (fun i => qq88 (qq94.run (qq103.run i)))
        (@Transfer.Prog.models_empty qq103.stage) (Rep.reidx (Rep.reidx qq89 qq94) qq103) :); have qq110 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Option (Fin N)) qq97 _ qq99 _ (fun i => qq95 (qq103.run i)) qq109
        (Rep.reidx qq96 qq103) :); have qq111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin N) qq106 _ qq108 _ qq104 qq110 qq105 :); have qq113 := (@Transfer.tr_std qq103.stage Type (Option (Fin N) × Fin N) :);
        have qq114 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (fixed (Option (Fin N) × Fin N)) _ (fun i => Option (Fin N) × Fin N) qq109 qq113 :); have qq115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq114 :);
        have qq116 := (@Transfer.Prog.fits qq103.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × (ρ.1.2 → Fin N)) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) (fun ρ x => (ρ.1.2 x, ρ.2 x)) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2 → Fin N) qq106 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) qq97 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) qq7 Transfer.Prog.empty qq25) qq99) qq108) qq112 (fun i => ⟨⟨⟨PUnit.unit, qq88 (qq94.run (qq103.run i))⟩, qq95 (qq103.run i)⟩, qq104 i⟩) qq111 qq115 :); (Transfer.doneBase qq103.stage _ qq116 :) :);
        (Transfer.discharge _ _ qq106 _ _ qq102 qq117 :) :); (Transfer.discharge _ _ qq97 _ _ qq93 qq118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq87 (Type 1) Type) qq119 :)
      let qq132 := Arr qq15 qq91
      have qq139 := fun (qq122 : ShelfModel.Stage) => have qq137 := (fun (qq123 : ShelfModel.Sample → ℕ) (qq124 : Rep qq122 qq29 qq123) => have qq135 := (fun (qq125 : ShelfModel.Sample → ℕ) (qq126 : Rep qq122 qq12 qq125) =>
        have qq127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ qq125 (@Transfer.Prog.models_empty qq122) qq126 :); have qq128 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq127 :);
        have qq129 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => Fin (qq125 i)) (@Transfer.Prog.models_empty qq122) qq128 :); have qq130 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq91 _ (fun i => Option
        (Fin N)) qq129 (@Transfer.tr_std qq122 Type (Option (Fin N))) :); have qq131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq130 :); have qq133 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq29 _ qq123 qq127 qq124 :); have qq134 := (@Transfer.Prog.fits qq122 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Option (Fin N)) (fun ρ => ledgeBin N ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq12) qq29) qq132 (fun i => ⟨⟨PUnit.unit, qq125 i⟩, qq123 i⟩) qq133 qq131 :); (Transfer.doneBase qq122 _ qq134 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq122 Type ℕ) qq135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq122 Type ℕ) qq137 :)
      have qq148 := @icomp._proof_1 qq8 qq67 (fixed (Fin N)) qq107 (hpGet q)
      have qq180 := fun (qq1 : ShelfModel.Stage) => have qq178 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (jScale u s none)) _ qq10 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i => upDy
        (Nat.cast (qq2 i) * jScale u s none)) (@Transfer.Prog.models_empty qq1) qq11 :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq13 :); have qq176 := (fun (qq5 : ShelfModel.Sample → Type)
        (qq6 : Rep qq1 qq8 qq5) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq8 _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => Fin (upDy
        (Nat.cast (qq2 i) * jScale u s none))) qq9 qq14 :); have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ qq16 :); have qq175 := (fun (qq18 : Reidx qq1) (qq19 : (i : ShelfModel.Sample) → Port (qq5 (qq18.run i))
        (Fin (upDy (Nat.cast (qq2 (qq18.run i)) * jScale u s none)))) (qq20 : Rep qq18.stage p qq19) => have qq173 := (fun (qq22 : Reidx qq18.stage) (qq23 : (i : ShelfModel.Sample) → qq5 (qq18.run (qq22.run i)))
        (qq24 : Rep qq22.stage y qq23) => have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq8 _ (fun i => qq5 (qq18.run (qq22.run i))) (@Transfer.Prog.models_empty qq22.stage) (Rep.reidx (Rep.reidx qq6 qq18) qq22) :);
        have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 (qq18.run (qq22.run i))) (@Transfer.Prog.models_empty qq22.stage) (Rep.reidx (Rep.reidx qq3 qq18) qq22) :);
        have qq28 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * L u ^ 2)) _ qq27 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq29 _ (fun i => upDy (Nat.cast (qq2 (qq18.run
        (qq22.run i))) * (s * L u ^ 2))) (@Transfer.Prog.models_empty qq22.stage) qq28 :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq30 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq32 _
        (fun i => Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run i))) * (s * L u ^ 2)))) qq26 qq31 :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ qq33 :); have qq172 := (fun (qq35 : Reidx qq22.stage)
        (qq36 : (i : ShelfModel.Sample) → Port (qq5 (qq18.run (qq22.run (qq35.run i)))) (Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run i)))) * (s * L u ^ 2))))) (qq37 : Rep qq35.stage q qq36) => have qq39 := (Rep.reidx (Rep.reidx
        (Rep.reidx qq6 qq18) qq22) qq35 :); have qq171 := (fun (qq40 : Reidx qq35.stage) (qq41 : (i : ShelfModel.Sample) → qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))) (qq42 : Rep qq40.stage x qq41) =>
        have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _ (@Transfer.Prog.models_empty qq40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx qq3 qq18) qq22) qq35) qq40)) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i => upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none))
        (@Transfer.Prog.models_empty qq40.stage) qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq8 _ (fun i => qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))) (@Transfer.Prog.models_empty qq40.stage)
        (Rep.reidx qq39 qq40) :); have qq48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq46 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run
        (qq35.run (qq40.run i))))) * jScale u s none))) qq47 qq48 :); have qq50 := (Rep.reidx (@Rep.reidx _ qq21 _ p _ (@Rep.reidx _ qq21 _ p qq19 qq20 qq22) qq35) qq40 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) qq21 _ p _ (fun i => qq19 (qq22.run (qq35.run (qq40.run i)))) qq49 qq50 :); have qq52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq8 qq15 p) _ qq51 :); have qq54 := (@Transfer.Prog.models_push qq40.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq8) qq15) (hpGet p) (fun i =>
        ⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none))⟩) (fun i => (qq19 (qq22.run (qq35.run (qq40.run i)))).get) qq49 qq52 :);
        have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq8 _ y _ (fun i => qq23 (qq35.run (qq40.run i))) qq54 (Rep.reidx (Rep.reidx qq24 qq35) qq40) :); have qq56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq8 qq15
        (hpGet p) y) _ qq55 :); have qq57 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq12) (ieval (hpGet p) y) (fun i =>
        ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none)⟩) (fun i => (qq19 (qq22.run (qq35.run (qq40.run i)))).get (qq23 (qq35.run (qq40.run i)))) qq46 qq56 :);
        have qq58 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq12 (ieval (hpGet p) y)) _ qq57 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq43 _ (fun i => ((qq19 (qq22.run (qq35.run (qq40.run i)))).get
        (qq23 (qq35.run (qq40.run i)))).val) (@Transfer.Prog.models_empty qq40.stage) qq58 :); have qq60 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * L u ^ 2)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _
        (@Transfer.Prog.models_empty qq40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq18) qq22) qq35) qq40)) :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq29 _ (fun i => upDy
        (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))) (@Transfer.Prog.models_empty qq40.stage) qq60 :); have qq62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq8 qq32 q) _
        (@Transfer.Prog.models_push _ _ _ qq38 _ q _ _ (@Transfer.Prog.models_push _ _ _ qq7 _ qq32 _ _ qq47 (@Transfer.Prog.rep_readType _ _ _ _ _ qq61)) (@Rep.reidx _ qq38 _ q qq36 qq37 qq40)) :); have qq63 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq7 _ qq32 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))) qq47 (@Transfer.Prog.rep_readType _ _ _ _ _ qq61) :);
        have qq64 := (@Transfer.Prog.models_push qq40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq8 qq32) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) qq7 Transfer.Prog.empty qq8) qq32) (hpGet q) (fun i => ⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩) (fun i =>
        (qq36 (qq40.run i)).get) qq63 qq62 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq8 _ x _ qq41 qq64 qq42 :); have qq66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq8 qq32 (hpGet q) x) _ qq65 :);
        have qq68 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq67 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq29) (ieval (hpGet q) x) (fun i => ⟨PUnit.unit, upDy
        (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))⟩) (fun i => (qq36 (qq40.run i)).get (qq41 i)) qq61 qq66 :); have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq29 (ieval
        (hpGet q) x)) _ qq68 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq44 _ (fun i => ((qq36 (qq40.run i)).get (qq41 i)).val) qq59 qq69 :); have qq71 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat qq43 qq44) _ qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq43 + qq44) _ (fun i => ((qq19 (qq22.run (qq35.run (qq40.run i)))).get (qq23 (qq35.run
        (qq40.run i)))).val + ((qq36 (qq40.run i)).get (qq41 i)).val) (@Transfer.Prog.models_empty qq40.stage) qq71 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq8 _ x _ qq41 qq54 qq42 :);
        have qq76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq8 qq15 (hpGet p) x) _ qq75 :); have qq77 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq15
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq12) (ieval (hpGet p) x) (fun i => ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none)⟩) (fun i => (qq19
        (qq22.run (qq35.run (qq40.run i)))).get (qq41 i)) qq46 qq76 :); have qq78 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq12 (ieval (hpGet p) x)) _ qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq73 _ (fun i => ((qq19 (qq22.run (qq35.run (qq40.run i)))).get (qq41 i)).val) (@Transfer.Prog.models_empty qq40.stage) qq78 :); have qq80 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq8 qq32 (hpGet q) y) _
        (@Transfer.Prog.models_push _ _ _ qq8 _ y _ _ qq64 (Rep.reidx (Rep.reidx qq24 qq35) qq40)) :); have qq81 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq67 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        ℕ) (fixed ℕ) Transfer.Prog.empty qq29) (ieval (hpGet q) y) (fun i => ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))⟩) (fun i => (qq36 (qq40.run i)).get (qq23 (qq35.run
        (qq40.run i)))) qq61 qq80 :); have qq82 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq29 (ieval (hpGet q) y)) _ qq81 :); have qq83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq74 _ (fun i => ((qq36
        (qq40.run i)).get (qq23 (qq35.run (qq40.run i)))).val) qq79 qq82 :); have qq84 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat qq73 qq74) _ qq83 :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (qq73 + qq74) _ (fun i => ((qq19 (qq22.run (qq35.run (qq40.run i)))).get (qq41 i)).val + ((qq36 (qq40.run i)).get (qq23 (qq35.run (qq40.run i)))).val) qq72 qq84 :); have qq86 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ qq85 :); have qq140 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq139) _ (@Transfer.Prog.models_push _ _ _ _ _ qq29 _ _ qq46 qq60) :); have qq141 := (@Transfer.tr_std qq40.stage Type (Option
        (Fin N)) :); have qq142 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq91 _ (fun i => Option (Fin N)) qq49 qq141 :); have qq143 := (@Transfer.Prog.models_push qq40.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) qq132 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) qq7 Transfer.Prog.empty qq8) qq15) qq91) qq98 (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none))⟩, Option
        (Fin N)⟩) (fun i => ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))) qq142 qq140 :); have qq144 := (@Transfer.Prog.models_push qq40.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) qq53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq132 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq8) qq15) qq91) qq98) (hpGet p)
        (fun i => ⟨⟨⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none))⟩, Option (Fin N)⟩, ledgeBin N (upDy (Nat.cast (qq2 (qq18.run
        (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq19 (qq22.run (qq35.run (qq40.run i)))).get) qq143 qq52 :); have qq145 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 qq8 qq15 qq91 qq98
        (hpGet p)) _ qq144 :); have qq146 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq25 _ (fun i => qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))) (@Transfer.Prog.models_empty qq40.stage) (Rep.reidx qq39 qq40) :);
        have qq147 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) qq97 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq25) qq99 (fun i => ⟨PUnit.unit, qq5 (qq18.run
        (qq22.run (qq35.run (qq40.run i))))⟩) (fun i => ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq19 (qq22.run (qq35.run (qq40.run i)))).get) qq146 qq145 :);
        have qq149 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ qqi1 qq29) _ qq61 :); have qq150 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq67 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * (s * L u ^ 2)))) qq47 (@Transfer.Prog.rep_readType _ _ _ _ _ qq61) :); have qq151 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (fixed (Fin N)) _ (fun i => Fin N) qq150 (@Transfer.tr_std qq40.stage Type
        (Fin N)) :); have qq152 := (@Transfer.Prog.models_push qq40.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq67 (fixed (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => Type) qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq8) qq67) (fixed (Fin N))) qq107 (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq18.run
        (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩, Fin N⟩) (fun i => bucketStd N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * (s * L u ^ 2)))) qq151 qq149 :); have qq153 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq8 qq67 q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq150 (@Rep.reidx _ qq38 _ q qq36 qq37 qq40)) :);
        have qq154 := (@Transfer.Prog.models_push qq40.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr qq8 qq67) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq67 (fixed (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq8) qq67) (fixed (Fin N))) qq107) (hpGet q) (fun i => ⟨⟨⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast
        (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩, Fin N⟩, bucketStd N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq36 (qq40.run i)).get) qq152 qq153 :);
        have qq155 := (@Transfer.Prog.models_push qq40.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2 → Fin N) qq106 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) qq97
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq25) qq99) qq108 (fun i => ⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq19 (qq22.run (qq35.run (qq40.run i)))).get⟩) (fun i => bucketStd N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq36 (qq40.run i)).get) qq147
        (Transfer.Prog.rep_read _ _ _ _ _ qq148 _ qq154) :); have qq156 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq121) _ qq155 :); have qq157 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → Option (Fin N) × Fin N) qq112 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq25) (pairBins qq99 qq108) (fun i => ⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩) (fun i x =>
        ((ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq19 (qq22.run (qq35.run (qq40.run i)))).get) x, (bucketStd N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq36 (qq40.run i)).get) x)) qq146 qq156 :); have qq158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq25 _ y _ (fun i => qq23 (qq35.run (qq40.run i))) qq157 (Rep.reidx
        (Rep.reidx qq24 qq35) qq40) :); have qq159 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | a ≤ ledge N i.1 + tilt N i.2}) _ _ qq158 :); have qq160 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) qq25 _ x _ qq41 qq157 qq42 :); have qq161 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | a - skid N ≤ ledge N i.1 + tilt N i.2}) _ _ qq160 :); have qq162 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq44 _ (fun i => ((qq36 (qq40.run i)).get (qq41 i)).val) (@Transfer.Prog.models_empty qq40.stage) qq69 :); have qq163 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq74 _ (fun i => ((qq36 (qq40.run i)).get
        (qq23 (qq35.run (qq40.run i)))).val) qq162 qq82 :); have qq164 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq163 :); have qq165 := (Transfer.tr_arrow _ _ _ _ qq164 (Transfer.tr_arrow _ _ _ _ qq159 qq161) :);
        have qq169 := (fun (qq166 : ShelfModel.Sample) => let qq167 := (qq22.run (qq35.run (qq40.run qq166)) :); (qqq0 (qq2 (qq18.run qq167)) (qq5 (qq18.run qq167)) (qq19 qq167) (qq23 (qq35.run (qq40.run qq166))) (qq36 (qq40.run qq166))
        (qq41 qq166) :) :); have qq170 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ qq86 qq165) qq169 :); (Transfer.doneBase qq40.stage _ qq170 :) :); (Transfer.discharge _ _ _ _ _ qq39 qq171 :) :);
        (Transfer.discharge _ _ qq38 _ _ qq34 qq172 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq6 qq18) qq173 :) :); (Transfer.discharge _ _ qq21 _ _ qq17 qq175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1
        (Type 1) Type) qq176 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq178 :)
      exact Transfer.doneClose _ _ qq180); clear x y he p q; intro capture capture p y q x)
  intro h k hy
  exact sub_le_iff_le_add.mpr (le_trans hy (total_bound N _ _ _ _ k h))

set_option maxHeartbeats 4000000 in
lemma send_overflow (hf : f.Rat D.n) (hh : Overflow W f) (a : ℝ) :
    (t.act f).map (cut (shift (W.offset t N) C0) a) ≤ cut (W.rail t N) (a - skid N) := by
  rw [rail_eq, cut_shift]
  unfold offset Tape.offset
  rw [Blocks.cut_flag, Blocks.cut_flag]
  refine t.specAction.map_blocks_mask hf fun x y g he => ?_
  have h := hh x y g he
  unfold bins label
  generalize W.fl = p at h ⊢
  generalize W.probe = q at h ⊢
  revert h
  (suffices qqq0 : ∀ (capture : ℕ) (capture_1 : Type) (q : Port capture_1 (Fin (upDy (Nat.cast capture * (s * L u ^ 2))))) (x : capture_1) (p : Port capture_1 (Fin (upDy (Nat.cast capture * jScale u s none)))) (y : capture_1), upDy
     (Nat.cast capture * jScale u s none) + (q.get x).val ≤ (p.get x).val + (q.get y).val → (bucketStd N (upDy (Nat.cast capture * (s * L u ^ 2))) ∘ q.get) y ∈ {i | a - C0 ≤ tilt N i} → (fun x => ((ledgeBin N (upDy
     (Nat.cast capture * (s * L u ^ 2))) ∘ p.get) x, (bucketStd N (upDy (Nat.cast capture * (s * L u ^ 2))) ∘ q.get) x)) x ∈ {i | a - skid N ≤ ledge N i.1 + tilt N i.2} from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      let qq4 := D.n
      let qq7 := GermKit.U.standard Type
      let qq8 := D.S
      let qq12 := k u qq4 s
      let qq15 := Probe u qq4 s
      let qq21 := HP qq8 qq15
      let qq25 := (ActData.script D).S
      let qq29 := j u qq4 s none
      let qq32 := HFin qq29
      let qq38 := HP qq8 qq32
      let qq43 := hval (ieval (hpGet q) x)
      let qq57 := HFin qq12
      let qq63 := hval (ieval (hpGet p) x)
      let qq64 := hval (ieval (hpGet q) y)
      let qq66 := Arr qq8 qq32
      let qq82 := bucket N qq12
      have qq83 := @icomp._proof_1 qq8 qq57 (fixed (Fin N)) qq82 (hpGet q)
      let qq90 := Arr qq25 (fixed (Fin N))
      let qq91 := icomp qq82 (hpGet q)
      let qq100 := fixed (Option (Fin N))
      let qq106 := Arr qq25 qq100
      let qq107 := ledgeBins N qq29 qq12
      let qq108 := icomp qq107 (hpGet p)
      let qq118 := Arr qq25 (fixed (Option (Fin N) × Fin N))
      have qq127 := fun (qq96 : ShelfModel.Stage) => have qq125 := (fun (qq97 : ShelfModel.Sample → Type) (qq98 : Rep qq96 qq25 qq97) => have qq99 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq25 _ qq97
        (@Transfer.Prog.models_empty qq96) qq98 :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq100 _ (fun i => Option (Fin N)) qq99 (@Transfer.tr_std qq96 Type (Option (Fin N))) :);
        have qq102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq101 :); have qq124 := (fun (qq103 : Reidx qq96) (qq104 : (i : ShelfModel.Sample) → qq97 (qq103.run i) → Option (Fin N))
        (qq105 : Rep qq103.stage qq108 qq104) => have qq109 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq25 _ (fun i => qq97 (qq103.run i)) (@Transfer.Prog.models_empty qq103.stage) (Rep.reidx qq98 qq103) :);
        have qq110 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (fixed (Fin N)) _ (fun i => Fin N) qq109 (@Transfer.tr_std qq103.stage Type (Fin N)) :); have qq111 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ qq110 :); have qq123 := (fun (qq112 : Reidx qq103.stage) (qq113 : (i : ShelfModel.Sample) → qq97 (qq103.run (qq112.run i)) → Fin N) (qq114 : Rep qq112.stage qq91 qq113) => have qq115 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq7 _ qq25 _ (fun i => qq97 (qq103.run (qq112.run i))) (@Transfer.Prog.models_empty qq112.stage) (Rep.reidx (Rep.reidx qq98 qq103) qq112) :); have qq116 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Option
        (Fin N)) qq106 _ qq108 _ (fun i => qq104 (qq112.run i)) qq115 (Rep.reidx qq105 qq112) :); have qq117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin N) qq90 _ qq91 _ qq113 qq116 qq114 :);
        have qq119 := (@Transfer.tr_std qq112.stage Type (Option (Fin N) × Fin N) :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (fixed (Option (Fin N) × Fin N)) _ (fun i => Option (Fin N) × Fin N) qq115 qq119 :);
        have qq121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq120 :); have qq122 := (@Transfer.Prog.fits qq112.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × (ρ.1.2 → Fin N)) (fun ρ =>
        ρ.1.1.2 → Option (Fin N) × Fin N) (fun ρ x => (ρ.1.2 x, ρ.2 x)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2 → Fin N) qq90 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → Option (Fin N)) qq106 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq25) qq108) qq91) qq118 (fun i => ⟨⟨⟨PUnit.unit, qq97 (qq103.run (qq112.run i))⟩, qq104 (qq112.run i)⟩, qq113 i⟩) qq117 qq121 :);
        (Transfer.doneBase qq112.stage _ qq122 :) :); (Transfer.discharge _ _ qq90 _ _ qq111 qq123 :) :); (Transfer.discharge _ _ qq106 _ _ qq102 qq124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq96 (Type 1) Type) qq125 :)
      let qq138 := Arr qq32 qq100
      have qq145 := fun (qq128 : ShelfModel.Stage) => have qq143 := (fun (qq129 : ShelfModel.Sample → ℕ) (qq130 : Rep qq128 qq12 qq129) => have qq141 := (fun (qq131 : ShelfModel.Sample → ℕ) (qq132 : Rep qq128 qq29 qq131) =>
        have qq133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq29 _ qq131 (@Transfer.Prog.models_empty qq128) qq132 :); have qq134 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq133 :);
        have qq135 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq32 _ (fun i => Fin (qq131 i)) (@Transfer.Prog.models_empty qq128) qq134 :); have qq136 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq100 _ (fun i => Option
        (Fin N)) qq135 (@Transfer.tr_std qq128 Type (Option (Fin N))) :); have qq137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq136 :); have qq139 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq12 _ qq129 qq133 qq130 :); have qq140 := (@Transfer.Prog.fits qq128 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Option (Fin N)) (fun ρ => ledgeBin N ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq29) qq12) qq138 (fun i => ⟨⟨PUnit.unit, qq131 i⟩, qq129 i⟩) qq139 qq137 :); (Transfer.doneBase qq128 _ qq140 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq128 Type ℕ) qq141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq128 Type ℕ) qq143 :)
      have qq173 := fun (qq1 : ShelfModel.Stage) => have qq171 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * L u ^ 2)) _ qq10 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i => upDy
        (Nat.cast (qq2 i) * (s * L u ^ 2))) (@Transfer.Prog.models_empty qq1) qq11 :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq13 :); have qq169 := (fun (qq5 : ShelfModel.Sample → Type) (qq6 : Rep qq1 qq8 qq5) =>
        have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq8 _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => Fin (upDy (Nat.cast
        (qq2 i) * (s * L u ^ 2)))) qq9 qq14 :); have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ qq16 :); have qq168 := (fun (qq18 : Reidx qq1) (qq19 : (i : ShelfModel.Sample) → Port (qq5 (qq18.run i)) (Fin (upDy
        (Nat.cast (qq2 (qq18.run i)) * (s * L u ^ 2))))) (qq20 : Rep qq18.stage q qq19) => have qq166 := (fun (qq22 : Reidx qq18.stage) (qq23 : (i : ShelfModel.Sample) → qq5 (qq18.run (qq22.run i))) (qq24 : Rep qq22.stage x qq23) =>
        have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq8 _ (fun i => qq5 (qq18.run (qq22.run i))) (@Transfer.Prog.models_empty qq22.stage) (Rep.reidx (Rep.reidx qq6 qq18) qq22) :);
        have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 (qq18.run (qq22.run i))) (@Transfer.Prog.models_empty qq22.stage) (Rep.reidx (Rep.reidx qq3 qq18) qq22) :);
        have qq28 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (jScale u s none)) _ qq27 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq29 _ (fun i => upDy (Nat.cast (qq2 (qq18.run
        (qq22.run i))) * jScale u s none)) (@Transfer.Prog.models_empty qq22.stage) qq28 :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq30 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq32 _
        (fun i => Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run i))) * jScale u s none))) qq26 qq31 :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ qq33 :); have qq165 := (fun (qq35 : Reidx qq22.stage)
        (qq36 : (i : ShelfModel.Sample) → Port (qq5 (qq18.run (qq22.run (qq35.run i)))) (Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run i)))) * jScale u s none)))) (qq37 : Rep qq35.stage p qq36) => have qq39 := (Rep.reidx (Rep.reidx
        (Rep.reidx qq6 qq18) qq22) qq35 :); have qq164 := (fun (qq40 : Reidx qq35.stage) (qq41 : (i : ShelfModel.Sample) → qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))) (qq42 : Rep qq40.stage y qq41) =>
        have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _ (@Transfer.Prog.models_empty qq40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx qq3 qq18) qq22) qq35) qq40)) :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq29 _ (fun i => upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none))
        (@Transfer.Prog.models_empty qq40.stage) qq44 :); have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * L u ^ 2)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _ (@Transfer.Prog.models_empty qq40.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq18) qq22) qq35) qq40)) :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i => upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * (s * L u ^ 2))) (@Transfer.Prog.models_empty qq40.stage) qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq8 _ (fun i => qq5 (qq18.run (qq22.run (qq35.run (qq40.run i)))))
        (@Transfer.Prog.models_empty qq40.stage) (Rep.reidx qq39 qq40) :); have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq47 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq15 _ (fun i => Fin (upDy
        (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))) qq48 qq49 :); have qq51 := (Rep.reidx (@Rep.reidx _ qq21 _ q _ (@Rep.reidx _ qq21 _ q qq19 qq20 qq22) qq35) qq40 :);
        have qq52 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) qq21 _ q _ (fun i => qq19 (qq22.run (qq35.run (qq40.run i)))) qq50 qq51 :); have qq53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq8 qq15 q) _ qq52 :);
        have qq54 := (@Transfer.Prog.models_push qq40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq8 qq15) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) qq7 Transfer.Prog.empty qq8) qq15) (hpGet q) (fun i => ⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩) (fun i =>
        (qq19 (qq22.run (qq35.run (qq40.run i)))).get) qq50 qq53 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq8 _ x _ (fun i => qq23 (qq35.run (qq40.run i))) qq54 (Rep.reidx (Rep.reidx qq24 qq35) qq40) :);
        have qq56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq8 qq15 (hpGet q) x) _ qq55 :); have qq58 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq57
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq12) (ieval (hpGet q) x) (fun i => ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))⟩) (fun i => (qq19
        (qq22.run (qq35.run (qq40.run i)))).get (qq23 (qq35.run (qq40.run i)))) qq47 qq56 :); have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq12 (ieval (hpGet q) x)) _ qq58 :); have qq60 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ qq43 _ (fun i => ((qq19 (qq22.run (qq35.run (qq40.run i)))).get (qq23 (qq35.run (qq40.run i)))).val) qq45 qq59 :); have qq61 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat qq29 qq43) _ qq60 :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq29 + qq43) _ (fun i => upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * jScale u s none) + ((qq19 (qq22.run (qq35.run (qq40.run i)))).get (qq23 (qq35.run (qq40.run i)))).val) (@Transfer.Prog.models_empty qq40.stage) qq61 :); have qq65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 qq8 qq32 p) _ (@Transfer.Prog.models_push _ _ _ qq38 _ p _ _ (@Transfer.Prog.models_push _ _ _ qq7 _ qq32 _ _ qq48 (@Transfer.Prog.rep_readType _ _ _ _ _ qq45)) (@Rep.reidx _ qq38 _ p qq36 qq37 qq40)) :);
        have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq32 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none))) qq48 (@Transfer.Prog.rep_readType _ _ _ _ _ qq45) :);
        have qq68 := (@Transfer.Prog.models_push qq40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq66 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) qq7 Transfer.Prog.empty qq8) qq32) (hpGet p) (fun i => ⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none))⟩) (fun i =>
        (qq36 (qq40.run i)).get) qq67 qq65 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq8 _ x _ (fun i => qq23 (qq35.run (qq40.run i))) qq68 (Rep.reidx (Rep.reidx qq24 qq35) qq40) :);
        have qq70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq8 qq32 (hpGet p) x) _ qq69 :); have qq71 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq32
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq29) (ieval (hpGet p) x) (fun i => ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none)⟩) (fun i => (qq36
        (qq40.run i)).get (qq23 (qq35.run (qq40.run i)))) qq45 qq70 :); have qq72 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq29 (ieval (hpGet p) x)) _ qq71 :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq63 _ (fun i => ((qq36 (qq40.run i)).get (qq23 (qq35.run (qq40.run i)))).val) (@Transfer.Prog.models_empty qq40.stage) qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq8 _ y _ qq41 qq54 qq42 :);
        have qq75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq8 qq15 (hpGet q) y) _ qq74 :); have qq76 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq57
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq12) (ieval (hpGet q) y) (fun i => ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))⟩) (fun i => (qq19
        (qq22.run (qq35.run (qq40.run i)))).get (qq41 i)) qq47 qq75 :); have qq77 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq12 (ieval (hpGet q) y)) _ qq76 :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq64 _ (fun i => ((qq19 (qq22.run (qq35.run (qq40.run i)))).get (qq41 i)).val) qq73 qq77 :); have qq79 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat qq63 qq64) _ qq78 :);
        have qq80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq63 + qq64) _ (fun i => ((qq36 (qq40.run i)).get (qq23 (qq35.run (qq40.run i)))).val + ((qq19 (qq22.run (qq35.run (qq40.run i)))).get (qq41 i)).val) qq62 qq79 :);
        have qq81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq80 :); have qq84 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ qqi1 qq12) _ qq47 :); have qq85 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq7 _ qq57 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))) qq48 qq49 :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (fixed (Fin N)) _ (fun i =>
        Fin N) qq85 (@Transfer.tr_std qq40.stage Type (Fin N)) :); have qq87 := (@Transfer.Prog.models_push qq40.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq57 (fixed (Fin N))) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq8) qq57) (fixed (Fin N))) qq82
        (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩, Fin N⟩) (fun i => bucketStd N (upDy (Nat.cast (qq2 (qq18.run
        (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))) qq86 qq84 :); have qq88 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq8 qq57 q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq85 qq51) :);
        have qq89 := (@Transfer.Prog.models_push qq40.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr qq8 qq57) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq57 (fixed (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq8) qq57) (fixed (Fin N))) qq82) (hpGet q) (fun i => ⟨⟨⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast
        (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩, Fin N⟩, bucketStd N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq19 (qq22.run (qq35.run
        (qq40.run i)))).get) qq87 qq88 :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq25 _ (fun i => qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))) (@Transfer.Prog.models_empty qq40.stage)
        (Rep.reidx qq39 qq40) :); have qq93 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) qq90 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq25) qq91 (fun i =>
        ⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩) (fun i => bucketStd N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq19 (qq22.run (qq35.run (qq40.run i)))).get) qq92
        (Transfer.Prog.rep_read _ _ _ _ _ qq83 _ qq89) :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq25 _ y _ qq41 qq93 qq42 :); have qq95 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ρ.2 ∈ {i | a - C0 ≤ tilt N i}) _ _ qq94 :); have qq146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq145) _ (@Transfer.Prog.models_push _ _ _ _ _ qq12 _ _ qq45 qq46) :);
        have qq147 := (@Transfer.tr_std qq40.stage Type (Option (Fin N)) :); have qq148 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq100 _ (fun i => Option (Fin N)) qq67 qq147 :);
        have qq149 := (@Transfer.Prog.models_push qq40.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq138 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq8) qq32) qq100) qq107 (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy
        (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * jScale u s none))⟩, Option (Fin N)⟩) (fun i => ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))) qq148 qq146 :);
        have qq150 := (@Transfer.Prog.models_push qq40.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) qq66 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) qq138 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) qq7 Transfer.Prog.empty qq8) qq32) qq100) qq107) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * jScale u s none))⟩, Option (Fin N)⟩, ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq36 (qq40.run i)).get) qq149 qq65 :);
        have qq151 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 qq8 qq32 qq100 qq107 (hpGet p)) _ qq150 :); have qq152 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) qq106
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq25) qq108 (fun i => ⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩) (fun i => ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq36 (qq40.run i)).get) qq92 qq151 :); have qq153 := (@Transfer.Prog.models_push qq40.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2 → Fin N) qq90
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) qq106 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq25) qq108) qq91 (fun i => ⟨⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))⟩, ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq36 (qq40.run i)).get⟩) (fun i => bucketStd N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run
        (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq19 (qq22.run (qq35.run (qq40.run i)))).get) qq152 (Transfer.Prog.rep_read _ _ _ _ _ qq83 _ qq89) :); have qq154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq127) _ qq153 :);
        have qq155 := (@Transfer.Prog.models_push qq40.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N) × Fin N) qq118 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq7 Transfer.Prog.empty qq25) (pairBins qq108 qq91) (fun i =>
        ⟨PUnit.unit, qq5 (qq18.run (qq22.run (qq35.run (qq40.run i))))⟩) (fun i x => ((ledgeBin N (upDy (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq36 (qq40.run i)).get) x, (bucketStd N (upDy
        (Nat.cast (qq2 (qq18.run (qq22.run (qq35.run (qq40.run i))))) * (s * L u ^ 2))) ∘ (qq19 (qq22.run (qq35.run (qq40.run i)))).get) x)) qq92 qq154 :); have qq156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq25 _ x _ (fun i =>
        qq23 (qq35.run (qq40.run i))) qq155 (Rep.reidx (Rep.reidx qq24 qq35) qq40) :); have qq157 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | a - skid N ≤ ledge N i.1 + tilt N i.2}) _ _ qq156 :);
        have qq158 := (Transfer.tr_arrow _ _ _ _ qq81 (Transfer.tr_arrow _ _ _ _ qq95 qq157) :); have qq162 := (fun (qq159 : ShelfModel.Sample) => let qq160 := (qq22.run (qq35.run (qq40.run qq159)) :); (qqq0 (qq2 (qq18.run qq160)) (qq5
        (qq18.run qq160)) (qq19 qq160) (qq23 (qq35.run (qq40.run qq159))) (qq36 (qq40.run qq159)) (qq41 qq159) :) :); (Transfer.doneBase qq40.stage _ (Transfer.finish _ _ qq158 qq162) :) :); (Transfer.discharge _ _ _ _ _ qq39 qq164 :) :);
        (Transfer.discharge _ _ qq38 _ _ qq34 qq165 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq6 qq18) qq166 :) :); (Transfer.discharge _ _ qq21 _ _ qq17 qq168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1
        (Type 1) Type) qq169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq171 :)
      exact Transfer.doneClose _ _ qq173); clear x y he p q; intro capture capture q x p y)
  intro h hy
  exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp hy).trans (overflow_bound N _ _ _ h))

lemma stable_shelf (hf : f.Rat D.n)
    (hd : ∀ x y g, f.coeff x y g ≠ 0 → W.fl x = W.fl y) (a : ℝ) :
    t.Stable f (cut (W.shelf t N) a) := by
  refine t.specAction.stable_flag hf (fun x y g he => ?_) a
  have h := hd x y g he
  unfold bins
  generalize W.fl = p at h ⊢
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (p : Port capture_1 (Fin (upDy (Nat.cast capture * jScale u s none)))) (x y : capture_1), p.get x = p.get y → ledge N ((ledgeBin N (upDy
     (Nat.cast capture * (s * L u ^ 2))) ∘ p.get) y) ≤ ledge N ((ledgeBin N (upDy (Nat.cast capture * (s * L u ^ 2))) ∘ p.get) x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := D.n
      let q7 := GermKit.U.standard Type
      let q8 := D.S
      let q12 := j u q4 s none
      let q15 := HFin q12
      let q21 := HP q8 q15
      let q25 := (ActData.script D).S
      let q36 := Arr q8 q15
      let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q15
      let q46 := fixed (Option (Fin N))
      let q47 := k u q4 s
      let q48 := ledgeBins N q12 q47
      let q66 := Arr q15 q46
      have q72 := fun (q55 : ShelfModel.Stage) => have q70 := (fun (q56 : ShelfModel.Sample → ℕ) (q57 : Rep q55 q47 q56) => have q68 := (fun (q58 : ShelfModel.Sample → ℕ) (q59 : Rep q55 q12 q58) => have q60 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q12 _ q58 (@Transfer.Prog.models_empty q55) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q15 _ (fun i => Fin
        (q58 i)) (@Transfer.Prog.models_empty q55) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q46 _ (fun i => Option (Fin N)) q62 (@Transfer.tr_std q55 Type (Option (Fin N))) :);
        have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ q56 q60 q57 :); have q67 := (@Transfer.Prog.fits q55
        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Option (Fin N)) (fun ρ => ledgeBin N ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q12) q47) q66 (fun i => ⟨⟨PUnit.unit, q58 i⟩, q56 i⟩) q65 q64 :); (Transfer.doneBase q55 _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type ℕ) q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type ℕ) q70 :)
      let q76 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 q37 q46
      have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => upDy (Nat.cast (q2 i) * jScale u s none))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q96 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q8 q5) => have q9 := (Transfer.Prog.models_push _
        (fun ρ => Type) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q15 _ (fun i => Fin (upDy (Nat.cast (q2 i) * jScale u s none))) q9 q14 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q95 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Port (q5 (q18.run i)) (Fin (upDy (Nat.cast (q2 (q18.run i)) * jScale u s none))))
        (q20 : Rep q18.stage p q19) => have q93 := (fun (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q5 (q18.run (q22.run i))) (q24 : Rep q22.stage x q23) => have q91 := (fun (q26 : Reidx q22.stage)
        (q27 : (i : ShelfModel.Sample) → q5 (q18.run (q22.run (q26.run i)))) (q28 : Rep q26.stage y q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q18.run (q22.run (q26.run i))))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q22) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q18.run (q22.run (q26.run i))))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q22) q26) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ q30 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => upDy (Nat.cast (q2 (q18.run (q22.run (q26.run i)))) * jScale u s none)) (@Transfer.Prog.models_empty q26.stage) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q15 _ (fun i => Fin (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run i)))) * jScale u s none))) q29 q33 :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q8 q15 p) _ (@Transfer.Prog.models_push _ _ _ q21 _ p _ _ q34 (@Rep.reidx _ q21 _ p _ (@Rep.reidx _ q21 _ p q19 q20 q22) q26)) :);
        have q38 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q36 q37 (hpGet p) (fun i => ⟨⟨PUnit.unit, q5 (q18.run (q22.run (q26.run i)))⟩, Fin (upDy (Nat.cast (q2 (q18.run (q22.run
        (q26.run i)))) * jScale u s none))⟩) (fun i => (q19 (q22.run (q26.run i))).get) q34 q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ x _ (fun i => q23 (q26.run i)) q38 (Rep.reidx q24 q26) :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q15 (hpGet p) x) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _ q27 q38 q28 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q8 q15 (hpGet p) y) _ q41 :); have q43 := (Transfer.tr_eq _ _ (ieval (hpGet p) x) (ieval (hpGet p) y) _ _ q40 q42 :); have q90 := (fun (q44 : Reidx q26.stage) (q45 : ∀ (i : ShelfModel.Sample), (q19 (q22.run (q26.run
        (q44.run i)))).get (q23 (q26.run (q44.run i))) = (q19 (q22.run (q26.run (q44.run i)))).get (q27 (q44.run i))) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => upDy (Nat.cast (q2 (q18.run (q22.run
        (q26.run (q44.run i))))) * jScale u s none)) (@Transfer.Prog.models_empty q44.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q22) q26) q44))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q18) q22) q26) q44 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q18.run (q22.run (q26.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q51 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q15 _ (fun i => Fin (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * jScale u s none))) q52 q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ q46 _ (fun i => Option (Fin N)) q53 (@Transfer.tr_std q44.stage Type (Option (Fin N))) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2)) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q22) q26) q44)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i =>
        upDy (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * (s * L u ^ 2))) q49 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q74 :); have q77 := (@Transfer.Prog.models_push q44.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q66 q76 q48 (fun i => ⟨⟨⟨PUnit.unit, q5 (q18.run (q22.run (q26.run (q44.run i))))⟩, Fin (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run
        (q44.run i))))) * jScale u s none))⟩, Option (Fin N)⟩) (fun i => ledgeBin N (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * (s * L u ^ 2)))) q54 q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) q21 _ p _ (fun i => q19 (q22.run (q26.run (q44.run i)))) q53 (@Rep.reidx _ q21 _ p _ (@Rep.reidx _ q21 _ p _ (@Rep.reidx _ q21 _ p q19 q20 q22) q26) q44) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q8 q15 p) _ q78 :); have q80 := (@Transfer.Prog.models_push q44.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q36 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q66 q76 q48) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q18.run (q22.run (q26.run (q44.run i))))⟩, Fin (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run
        (q44.run i))))) * jScale u s none))⟩, Option (Fin N)⟩, ledgeBin N (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * (s * L u ^ 2)))⟩) (fun i => (q19 (q22.run (q26.run (q44.run i)))).get) q77 q79 :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q8 q15 q46 q48 (hpGet p)) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q25 _ (fun i => q5 (q18.run (q22.run (q26.run (q44.run i)))))
        (@Transfer.Prog.models_empty q44.stage) q51 :); have q83 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) (Arr q25 q46) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q7 Transfer.Prog.empty q25) (icomp q48 (hpGet p)) (fun i => ⟨PUnit.unit, q5 (q18.run (q22.run (q26.run (q44.run i))))⟩) (fun i => ledgeBin N (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run
        (q44.run i))))) * (s * L u ^ 2))) ∘ (q19 (q22.run (q26.run (q44.run i)))).get) q82 q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q25 _ y _ (fun i => q27 (q44.run i)) q83 (Rep.reidx q28 q44) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q25 _ x _ (fun i => q23 (q26.run (q44.run i))) q84 (Rep.reidx (Rep.reidx q24 q26) q44) :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => ledge N
        (ρ.1.1.2 ρ.1.2) ≤ ledge N (ρ.1.1.2 ρ.2)) _ _ q85 :); have q88 := (fun (q87 : ShelfModel.Sample) => q0 _ _ _ _ _ (q45 q87) :); (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q86 q88) :) :);
        (Transfer.dischargeProof _ _ _ h _ q43 q90 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q18) q22) q91 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q18) q93 :) :); (Transfer.discharge _ _ q21 _ _ q17 q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q98 :)
      exact Transfer.doneClose _ _ q100); clear x y he p h; intro capture capture p x y h)
  simp [h]

lemma warp_rail (hf : f.Rat D.n) (ht : Tri W f)
    (hd : ∀ x y g, f.coeff x y g ≠ 0 → W.fl x = W.fl y) :
    warp (t.act f) (W.rail t N) = W.rail t N := by
  rw [rail, warp_cadd, ht.offset hf, warp_eq (stable_shelf t N hf hd)]

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
