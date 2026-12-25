-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Offset
public import OAI.NumberTheory.ShaFiniteness.Activation.Ledge

/- Modified from ShaFiniteness.Activation.Ledge; see also credits in ShaFiniteness. -/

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

open OAI.NumberTheory.RankCircuits NSA EC ParamV Stage OAI.NumberTheory.HeckeWeil.AR

section
variable (N : ℕ)

variable [NeZero N] {j k : ℕ}

private lemma grade_approxV (i : Fin j) (p : Fin k) :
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

private lemma total_boundV (i i' : Fin j) (p p' : Fin k) (hp : p'.val ≤ p.val)
    (h : i.val + p'.val ≤ i'.val + p.val) :
    ledge N (ledgeBin N k i) + tilt N (bucketStd N k p) ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  refine (grade_approxV N i p).2.trans (max_le ?_ (add_le_add_left ?_ _))
  · exact (add_le_add (ledge_bounds N _).1
      (tilt_strictAnti.antitone (bucketStd_mono hp))).trans (le_add_of_nonneg_right (skid_nonneg N))
  · refine le_trans ?_ (grade_approxV N i' p').1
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

private lemma overflow_boundV (i' : Fin j) (p p' : Fin k)
    (h : j + p'.val ≤ i'.val + p.val) :
    tilt N (bucketStd N k p) + C0 ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  have e := (bucketStd_tilt_bounds N p).2
  rw [mul_div_assoc] at e
  refine le_trans ?_ (add_le_add_left (grade_approxV N i' p').1 _)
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

private lemma offset_eqV {b : D.S ⟶ᵢ fixed α} {c : D.S ⟶ᵢ fixed β}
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

private lemma offset_addV (b : D.S ⟶ᵢ fixed α) (s r : α → ℝ) :
    cadd (t.offset b s) (t.offset b r) = t.offset b (fun i => s i + r i) := by
  let B := t.blocks b
  refine ((B.fits_flag s).cadd (B.fits_flag r)).ext_restr (B.fits_flag _) (fun i => ?_)
  erw [(B.fits_flag s).restr_cadd (B.fits_flag r), B.restr_flag, B.restr_flag, B.restr_flag]
  rw [cadd_anchor, anchor, shift_shift]; rfl

end

end

open Pas

variable {u : ParamV} {D : ActDataV u} {s : ℝ}

namespace WorkshopV

variable [FlagTheory.{1}] (W : WorkshopV D s)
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
  rw [rail, shelf, offset, ← offset_addV t (pairBins (W.bins N) (W.label N))
     (fun i => ledge N i.1) (fun i => tilt N i.2)]
  congr 1 <;> apply offset_eqV
  all_goals
    generalize W.bins N = b
    generalize W.label N = c
    (first
     | (suffices q0 : ∀ (capture : Type) (b : capture → Option (Fin N)) (c : capture → Fin N) (x : capture), ledge N (b x) = ledge N ((fun x => (b x, c x)) x).1 from (by
           set_option backward.isDefEq.respectTransparency false in
           let q4 := D.S
           let q18 := (ActDataV.script D).S
           let q23 := Arr q18 (fixed (Option (Fin N)))
           have q26 := @pairBins._proof_1 q18 (Option (Fin N)) (Fin N) b c
           have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Option (Fin N))) _ (fun i => Option (Fin N)) q5 (@Transfer.tr_std q1 Type (Option (Fin N))) :);
             have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q40 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Option (Fin N)) (q10 : Rep q8.stage b q9) =>
             have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) q11 (@Transfer.tr_std q8.stage Type (Fin N)) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q38 := (fun
             (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run i)) → Fin N) (q16 : Rep q14.stage c q15) => have q32 := (fun (q17 : Obj.El q18) (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → q2 (q8.run
             (q14.run (q19.run i)))) (q21 : Rep q19.stage q17 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((ActDataV.script D).S) _ (fun i => q2 (q8.run (q14.run (q19.run i))))
             (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Option (Fin N)) q23 _ b _ (fun i => q9 (q14.run (q19.run i))) q22
             (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b q9 q10 q14) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q18 _ q17 _ q20 q24 q21 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
             (GermKit.U.standard Type) _ q18 _ (fun i => q2 (q8.run (q14.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
             ρ.2 → Option (Fin N)) q23 _ b _ (fun i => q9 (q14.run (q19.run i))) q27 (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b q9 q10 q14) q19) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Fin N) (Arr q18 (fixed
             (Fin N))) _ c _ (fun i => q15 (q19.run i)) q28 (Rep.reidx q16 q19) :); have q30 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × ρ.1.2) (fun ρ => ρ.1.1.2 → Option
             (Fin N) × Fin N) (Arr q18 (fixed (Option (Fin N) × Fin N))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option
             (Fin N)) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q18) b) q17) (pairBins b c) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q19.run i)))⟩, q9 (q14.run
             (q19.run i))⟩, q20 i⟩) (fun i x => (q9 (q14.run (q19.run i)) x, q15 (q19.run i) x)) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q29) :); (Transfer.Prog.tr_readProp _ (fun ρ => ledge N (ρ.1.1.2 ρ.1.2) = ledge N
             (ρ.2 ρ.1.2).1) _ _ q30 :) :); have q33 := (@Transfer.tr_all q14.stage q18 (fun i => q2 (q8.run (q14.run i))) (fun x => Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option
             (Fin N))) × ρ.1.2) × (ρ.1.1.2 → Option (Fin N) × Fin N)) (fun ρ => ledge N (ρ.1.1.2 ρ.1.2) = ledge N (ρ.2 ρ.1.2).1) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) × ρ.1.2) (fun ρ =>
             ρ.1.1.2 → Option (Fin N) × Fin N) (Arr q18 (fixed (Option (Fin N) × Fin N))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
             (fun ρ => ρ.2 → Option (Fin N)) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q18) b) x) (pairBins b c))) (fun i x => ledge N (q9 (q14.run i) x) = ledge N (q9
             (q14.run i) x, q15 i x).1) (Rep.reidx (Rep.reidx q3 q8) q14) q32 :); have q36 := (fun (q34 : ShelfModel.Sample) => q0 (q2 (q8.run (q14.run q34))) (q9 (q14.run q34)) (q15 q34) :); (Transfer.doneBase q14.stage _
             (Transfer.finish _ _ q33 q36) :) :); (Transfer.discharge _ _ (Arr q4 (fixed (Fin N))) _ _ q13 q38 :) :); (Transfer.discharge _ _ (Arr q4 (fixed (Option (Fin N)))) _ _ q7 q40 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :)
           exact Transfer.doneClose _ _ q44); clear b c; intro capture b c)
     | (suffices q0 : ∀ (capture : Type) (c : capture → Fin N) (b : capture → Option (Fin N)) (x : capture), tilt N (c x) = tilt N ((fun x => (b x, c x)) x).2 from (by
           set_option backward.isDefEq.respectTransparency false in
           let q17 := (ActDataV.script D).S
           have q24 := @pairBins._proof_1 q17 (Option (Fin N)) (Fin N) b c
           have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) q4 (@Transfer.tr_std q1 Type (Fin N)) :);
             have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q36 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Fin N) (q9 : Rep q7.stage c q8) =>
             have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
             Type) (GermKit.U.standard Type) _ (fixed (Option (Fin N))) _ (fun i => Option (Fin N)) q10 (@Transfer.tr_std q7.stage Type (Option (Fin N))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
             have q34 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → Option (Fin N)) (q15 : Rep q13.stage b q14) => have q28 := (fun (q16 : Obj.El q17) (q18 : Reidx q13.stage)
             (q19 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q18.run i)))) (q20 : Rep q18.stage q16 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((ActDataV.script D).S) _ (fun i => q2
             (q7.run (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Fin N) (Arr q17 (fixed (Fin N))) _ c _
             (fun i => q8 (q13.run (q18.run i))) q21 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q8 q9 q13) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q17 _ q16 _ q19 q22 q20 :);
             have q25 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _ (@Transfer.Prog.models_push _ _ _ _ _ c _ _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q17 _ _
             (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q18)) (@Rep.reidx _ _ _ b q14 q15 q18)) (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q8 q9 q13) q18)) :);
             have q26 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) × ρ.1.2) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) (Arr q17 (fixed (Option (Fin N) × Fin N))) (Transfer.Prog.push
             ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) (fun ρ => ρ.1.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) (Arr q17 (fixed (Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
             (GermKit.U.standard Type) Transfer.Prog.empty q17) c) q16) (pairBins b c) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run (q18.run i)))⟩, q8 (q13.run (q18.run i))⟩, q19 i⟩) (fun i x => (q14 (q18.run i) x, q8 (q13.run
             (q18.run i)) x)) q23 q25 :); (Transfer.Prog.tr_readProp _ (fun ρ => tilt N (ρ.1.1.2 ρ.1.2) = tilt N (ρ.2 ρ.1.2).2) _ _ q26 :) :); have q29 := (@Transfer.tr_all q13.stage q17 (fun i => q2 (q7.run (q13.run i))) (fun x =>
             Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) × ρ.1.2) × (ρ.1.1.2 → Option (Fin N) × Fin N)) (fun ρ => tilt N (ρ.1.1.2 ρ.1.2) = tilt N (ρ.2 ρ.1.2).2) (Transfer.Prog.push
             ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) × ρ.1.2) (fun ρ => ρ.1.1.2 → Option (Fin N) × Fin N) (Arr q17 (fixed (Option (Fin N) × Fin N))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) (fun ρ =>
             ρ.1.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) (Arr q17 (fixed (Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) c) x) (pairBins b c)))
             (fun i x => tilt N (q8 (q13.run i) x) = tilt N (q14 i x, q8 (q13.run i) x).2) (Rep.reidx (Rep.reidx q3 q7) q13) q28 :); have q32 := (fun (q30 : ShelfModel.Sample) => q0 (q2 (q7.run (q13.run q30))) (q8 (q13.run q30))
             (q14 q30) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.discharge _ _ (Arr D.S (fixed (Option (Fin N)))) _ _ q12 q34 :) :); (Transfer.discharge _ _ (Arr D.S (fixed (Fin N))) _ _ q6 q36 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :)
           exact Transfer.doneClose _ _ q40); clear b c; intro capture c b))
    intro; rfl

variable {W} {f : D.script.R}

set_option maxHeartbeats 4000000 in
lemma send_rail (hf : f.Rat D.n) (ht : TriV W f) (hh : TotalV W f) (a : ℝ) :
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
      let qq7 := D.S
      let qq11 := j u qq4 s none
      let qq14 := HFin qq11
      let qq20 := HP qq7 qq14
      let qq24 := (ActDataV.script D).S
      let qq28 := k u qq4 s
      let qq31 := ProbeV u qq4 s
      let qq37 := HP qq7 qq31
      let qq42 := hval (ieval (hpGet p) y)
      let qq43 := hval (ieval (hpGet q) x)
      let qq52 := Arr qq7 qq14
      let qq66 := HFin qq28
      let qq72 := hval (ieval (hpGet p) x)
      let qq73 := hval (ieval (hpGet q) y)
      let qq86 := ledgeBins N qq11 qq28
      let qq87 := icomp qq86 (hpGet p)
      let qq88 := bucket N qq28
      let qq89 := icomp qq88 (hpGet q)
      have qq90 := @pairBins._proof_1 qq24 (Option (Fin N)) (Fin N) qq87 qq89
      have qq91 := @icomp._proof_1 qq7 qq14 (fixed (Option (Fin N))) qq86 (hpGet p)
      have qq99 := @icomp._proof_1 qq7 qq66 (fixed (Fin N)) qq88 (hpGet q)
      have qq130 := fun (qq1 : ShelfModel.Stage) => have qq128 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (jScale u s none)) _ qq9 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _ (fun i => upDy
        (Nat.cast (qq2 i) * jScale u s none)) (@Transfer.Prog.models_empty qq1) qq10 :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq12 :); have qq126 := (fun (qq5 : ShelfModel.Sample → Type)
        (qq6 : Rep qq1 qq7 qq5) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ qq14 _ (fun i => Fin (upDy (Nat.cast (qq2 i) * jScale u s none))) qq8 qq13 :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ qq15 :); have qq125 := (fun (qq17 : Reidx qq1)
        (qq18 : (i : ShelfModel.Sample) → Port (qq5 (qq17.run i)) (Fin (upDy (Nat.cast (qq2 (qq17.run i)) * jScale u s none)))) (qq19 : Rep qq17.stage p qq18) => have qq123 := (fun (qq21 : Reidx qq17.stage)
        (qq22 : (i : ShelfModel.Sample) → qq5 (qq17.run (qq21.run i))) (qq23 : Rep qq21.stage y qq22) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => qq5 (qq17.run (qq21.run i)))
        (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx (Rep.reidx qq6 qq17) qq21) :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 (qq17.run (qq21.run i)))
        (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx (Rep.reidx qq3 qq17) qq21) :); have qq27 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * L u ^ 2)) _ qq26 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq28 _ (fun i => upDy (Nat.cast (qq2 (qq17.run (qq21.run i))) * (s * L u ^ 2))) (@Transfer.Prog.models_empty qq21.stage) qq27 :); have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq29 :);
        have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq31 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run i))) * (s * L u ^ 2)))) qq25 qq30 :); have qq33 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ qq32 :); have qq122 := (fun (qq34 : Reidx qq21.stage) (qq35 : (i : ShelfModel.Sample) → Port (qq5 (qq17.run (qq21.run (qq34.run i)))) (Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run
        (qq34.run i)))) * (s * L u ^ 2))))) (qq36 : Rep qq34.stage q qq35) => have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq17) qq21) qq34 :); have qq121 := (fun (qq39 : Reidx qq34.stage) (qq40 : (i : ShelfModel.Sample) → qq5
        (qq17.run (qq21.run (qq34.run (qq39.run i))))) (qq41 : Rep qq39.stage x qq40) => have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _
        (@Transfer.Prog.models_empty qq39.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq17) qq21) qq34) qq39)) :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _ (fun i => upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none)) (@Transfer.Prog.models_empty qq39.stage) qq44 :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _
        (fun i => qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))) (@Transfer.Prog.models_empty qq39.stage) (Rep.reidx qq38 qq39) :); have qq47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq45 :);
        have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq14 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none))) qq46 qq47 :);
        have qq49 := (Rep.reidx (@Rep.reidx _ qq20 _ p _ (@Rep.reidx _ qq20 _ p qq18 qq19 qq21) qq34) qq39 :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) qq20 _ p _ (fun i => qq18 (qq21.run (qq34.run
        (qq39.run i)))) qq48 qq49 :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq7 qq14 p) _ qq50 :); have qq53 := (@Transfer.Prog.models_push qq39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) qq52 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq14) (hpGet p) (fun i =>
        ⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none))⟩) (fun i => (qq18 (qq21.run (qq34.run (qq39.run i)))).get) qq48 qq51 :);
        have qq54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq7 _ y _ (fun i => qq22 (qq34.run (qq39.run i))) qq53 (Rep.reidx (Rep.reidx qq23 qq34) qq39) :); have qq55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq14
        (hpGet p) y) _ qq54 :); have qq56 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq11) (ieval (hpGet p) y) (fun i =>
        ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none)⟩) (fun i => (qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq22 (qq34.run (qq39.run i)))) qq45 qq55 :);
        have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq11 (ieval (hpGet p) y)) _ qq56 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq42 _ (fun i => ((qq18 (qq21.run (qq34.run (qq39.run i)))).get
        (qq22 (qq34.run (qq39.run i)))).val) (@Transfer.Prog.models_empty qq39.stage) qq57 :); have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * L u ^ 2)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _
        (@Transfer.Prog.models_empty qq39.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq17) qq21) qq34) qq39)) :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq28 _ (fun i => upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) (@Transfer.Prog.models_empty qq39.stage) qq59 :); have qq61 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq7 qq31 q) _
        (@Transfer.Prog.models_push _ _ _ qq37 _ q _ _ (@Transfer.Prog.models_push _ _ _ _ _ qq31 _ _ qq46 (@Transfer.Prog.rep_readType _ _ _ _ _ qq60)) (@Rep.reidx _ qq37 _ q qq35 qq36 qq39)) :); have qq62 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ qq31 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))) qq46 (@Transfer.Prog.rep_readType _ _ _ _ _ qq60) :);
        have qq63 := (@Transfer.Prog.models_push qq39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq7 qq31) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq31) (hpGet q) (fun i => ⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run
        (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq35 (qq39.run i)).get) qq62 qq61 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq7 _ x _ qq40 qq63 qq41 :);
        have qq65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq31 (hpGet q) x) _ qq64 :); have qq67 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq66
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq28) (ieval (hpGet q) x) (fun i => ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))⟩) (fun i => (qq35
        (qq39.run i)).get (qq40 i)) qq60 qq65 :); have qq68 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq28 (ieval (hpGet q) x)) _ qq67 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq43 _ (fun i => ((qq35
        (qq39.run i)).get (qq40 i)).val) qq58 qq68 :); have qq70 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat qq42 qq43) _ qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq42 + qq43) _
        (fun i => ((qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq22 (qq34.run (qq39.run i)))).val + ((qq35 (qq39.run i)).get (qq40 i)).val) (@Transfer.Prog.models_empty qq39.stage) qq70 :); have qq74 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) qq7 _ x _ qq40 qq53 qq41 :); have qq75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq14 (hpGet p) x) _ qq74 :); have qq76 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × ℕ) (fun ρ =>
        Fin ρ.2) qq14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq11) (ieval (hpGet p) x) (fun i => ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none)⟩)
        (fun i => (qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq40 i)) qq45 qq75 :); have qq77 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq11 (ieval (hpGet p) x)) _ qq76 :); have qq78 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ qq72 _ (fun i => ((qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq40 i)).val) (@Transfer.Prog.models_empty qq39.stage) qq77 :); have qq79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq31 (hpGet q) y) _
        (@Transfer.Prog.models_push _ _ _ qq7 _ y _ _ qq63 (Rep.reidx (Rep.reidx qq23 qq34) qq39)) :); have qq80 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq66 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        ℕ) (fixed ℕ) Transfer.Prog.empty qq28) (ieval (hpGet q) y) (fun i => ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))⟩) (fun i => (qq35 (qq39.run i)).get (qq22 (qq34.run
        (qq39.run i)))) qq60 qq79 :); have qq81 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq28 (ieval (hpGet q) y)) _ qq80 :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq73 _ (fun i => ((qq35
        (qq39.run i)).get (qq22 (qq34.run (qq39.run i)))).val) qq78 qq81 :); have qq83 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat qq72 qq73) _ qq82 :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (qq72 + qq73) _ (fun i => ((qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq40 i)).val + ((qq35 (qq39.run i)).get (qq22 (qq34.run (qq39.run i)))).val) qq71 qq83 :); have qq85 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ qq84 :); have qq92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ledgeBins._proof_1 _ qqi1 qq11 qq28) _ (@Transfer.Prog.models_push _ _ _ _ _ qq28 _ _ qq45 qq59) :); have qq93 := (@Transfer.tr_std qq39.stage Type (Option
        (Fin N)) :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Option (Fin N))) _ (fun i => Option (Fin N)) qq48 qq93 :); have qq95 := (@Transfer.Prog.models_push qq39.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq14 (fixed (Option (Fin N)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq14) (fixed (Option (Fin N)))) qq86 (fun i => ⟨⟨⟨PUnit.unit, qq5
        (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none))⟩, Option (Fin N)⟩) (fun i => ledgeBin N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * (s * L u ^ 2)))) qq94 qq92 :); have qq96 := (@Transfer.Prog.models_push qq39.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) qq52 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq14 (fixed (Option (Fin N)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq14) (fixed (Option (Fin N)))) qq86) (hpGet p) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none))⟩, Option (Fin N)⟩, ledgeBin N (upDy (Nat.cast (qq2 (qq17.run (qq21.run
        (qq34.run (qq39.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq18 (qq21.run (qq34.run (qq39.run i)))).get) qq95 qq51 :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq24 _ (fun i => qq5
        (qq17.run (qq21.run (qq34.run (qq39.run i))))) (@Transfer.Prog.models_empty qq39.stage) (Rep.reidx qq38 qq39) :); have qq98 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) (Arr qq24
        (fixed (Option (Fin N)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq24) qq87 (fun i => ⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩) (fun i => ledgeBin N (upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq18 (qq21.run (qq34.run (qq39.run i)))).get) qq97 (Transfer.Prog.rep_read _ _ _ _ _ qq91 _ qq96) :); have qq100 := (Transfer.Prog.rep_read _ _ _ _ _
        (@bucket._proof_1 _ qqi1 qq28) _ qq60 :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq66 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * (s * L u ^ 2)))) qq46 (@Transfer.Prog.rep_readType _ _ _ _ _ qq60) :); have qq102 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) qq101
        (@Transfer.tr_std qq39.stage Type (Fin N)) :); have qq103 := (@Transfer.Prog.models_push qq39.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq66 (fixed (Fin N))) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq66) (fixed (Fin N))) qq88 (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * (s * L u ^ 2)))⟩, Fin N⟩) (fun i => bucketStd N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))) qq102 qq100 :); have qq104 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 qq7 qq66 q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq101 (@Rep.reidx _ qq37 _ q qq35 qq36 qq39)) :); have qq105 := (@Transfer.Prog.models_push qq39.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr qq7 qq66) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq66 (fixed
        (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq66) (fixed (Fin N))) qq88) (hpGet q) (fun i => ⟨⟨⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))⟩, Fin N⟩, bucketStd N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq35
        (qq39.run i)).get) qq103 qq104 :); have qq106 := (@Transfer.Prog.models_push qq39.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2 → Fin N) (Arr qq24 (fixed (Fin N))) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) (Arr qq24 (fixed (Option (Fin N)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq24) qq87) qq89 (fun i => ⟨⟨PUnit.unit, qq5
        (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, ledgeBin N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq18 (qq21.run (qq34.run (qq39.run i)))).get⟩) (fun i => bucketStd N (upDy (Nat.cast
        (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq35 (qq39.run i)).get) qq98 (Transfer.Prog.rep_read _ _ _ _ _ qq99 _ qq105) :); have qq107 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => ρ.2 → Option (Fin N) × Fin N) (Arr qq24 (fixed (Option (Fin N) × Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq24) (pairBins qq87 qq89) (fun i => ⟨PUnit.unit, qq5
        (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩) (fun i x => ((ledgeBin N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq18 (qq21.run (qq34.run (qq39.run i)))).get) x, (bucketStd N (upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq35 (qq39.run i)).get) x)) qq97 (Transfer.Prog.rep_read _ _ _ _ _ qq90 _ qq106) :); have qq108 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) qq24 _ y _ (fun i => qq22 (qq34.run (qq39.run i))) qq107 (Rep.reidx (Rep.reidx qq23 qq34) qq39) :); have qq109 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | a ≤ ledge N i.1 + tilt N i.2}) _ _ qq108 :);
        have qq110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq24 _ x _ qq40 qq107 qq41 :); have qq111 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | a - skid N ≤ ledge N i.1 + tilt N i.2}) _ _ qq110 :);
        have qq112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq43 _ (fun i => ((qq35 (qq39.run i)).get (qq40 i)).val) (@Transfer.Prog.models_empty qq39.stage) qq68 :); have qq113 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq73 _ (fun i => ((qq35 (qq39.run i)).get (qq22 (qq34.run (qq39.run i)))).val) qq112 qq81 :); have qq114 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq113 :); have qq115 := (Transfer.tr_arrow _ _ _ _ qq114
        (Transfer.tr_arrow _ _ _ _ qq109 qq111) :); have qq119 := (fun (qq116 : ShelfModel.Sample) => let qq117 := (qq21.run (qq34.run (qq39.run qq116)) :); (qqq0 (qq2 (qq17.run qq117)) (qq5 (qq17.run qq117)) (qq18 qq117) (qq22 (qq34.run
        (qq39.run qq116))) (qq35 (qq39.run qq116)) (qq40 qq116) :) :); have qq120 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ qq85 qq115) qq119 :); (Transfer.doneBase qq39.stage _ qq120 :) :);
        (Transfer.discharge _ _ _ _ _ qq38 qq121 :) :); (Transfer.discharge _ _ qq37 _ _ qq33 qq122 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq6 qq17) qq123 :) :); (Transfer.discharge _ _ qq20 _ _ qq16 qq125 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq128 :)
      exact Transfer.doneClose _ _ qq130); clear x y he p q; intro capture capture p y q x)
  intro h k hy
  exact sub_le_iff_le_add.mpr (le_trans hy (total_boundV N _ _ _ _ k h))

lemma send_overflow (hf : f.Rat D.n) (hh : OverflowV W f) (a : ℝ) :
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
      let qq7 := D.S
      let qq11 := k u qq4 s
      let qq14 := ProbeV u qq4 s
      let qq20 := HP qq7 qq14
      let qq24 := (ActDataV.script D).S
      let qq28 := j u qq4 s none
      let qq31 := HFin qq28
      let qq37 := HP qq7 qq31
      let qq42 := hval (ieval (hpGet q) x)
      let qq56 := HFin qq11
      let qq62 := hval (ieval (hpGet p) x)
      let qq63 := hval (ieval (hpGet q) y)
      let qq65 := Arr qq7 qq31
      let qq81 := bucket N qq11
      have qq82 := @icomp._proof_1 qq7 qq56 (fixed (Fin N)) qq81 (hpGet q)
      let qq89 := icomp qq81 (hpGet q)
      let qq94 := ledgeBins N qq28 qq11
      let qq95 := icomp qq94 (hpGet p)
      have qq96 := @pairBins._proof_1 qq24 (Option (Fin N)) (Fin N) qq95 qq89
      have qq97 := @icomp._proof_1 qq7 qq31 (fixed (Option (Fin N))) qq94 (hpGet p)
      have qq123 := fun (qq1 : ShelfModel.Stage) => have qq121 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * L u ^ 2)) _ qq9 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _ (fun i => upDy (Nat.cast
        (qq2 i) * (s * L u ^ 2))) (@Transfer.Prog.models_empty qq1) qq10 :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq12 :); have qq119 := (fun (qq5 : ShelfModel.Sample → Type) (qq6 : Rep qq1 qq7 qq5) =>
        have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ qq5 (@Transfer.Prog.models_empty qq1) qq6 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq14 _
        (fun i => Fin (upDy (Nat.cast (qq2 i) * (s * L u ^ 2)))) qq8 qq13 :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ qq15 :); have qq118 := (fun (qq17 : Reidx qq1) (qq18 : (i : ShelfModel.Sample) → Port
        (qq5 (qq17.run i)) (Fin (upDy (Nat.cast (qq2 (qq17.run i)) * (s * L u ^ 2))))) (qq19 : Rep qq17.stage q qq18) => have qq116 := (fun (qq21 : Reidx qq17.stage) (qq22 : (i : ShelfModel.Sample) → qq5 (qq17.run (qq21.run i)))
        (qq23 : Rep qq21.stage x qq22) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i => qq5 (qq17.run (qq21.run i))) (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx
        (Rep.reidx qq6 qq17) qq21) :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 (qq17.run (qq21.run i))) (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx (Rep.reidx qq3 qq17) qq21) :);
        have qq27 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (jScale u s none)) _ qq26 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq28 _ (fun i => upDy (Nat.cast (qq2 (qq17.run
        (qq21.run i))) * jScale u s none)) (@Transfer.Prog.models_empty qq21.stage) qq27 :); have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq29 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ qq31 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run i))) * jScale u s none))) qq25 qq30 :); have qq33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ qq32 :); have qq115 := (fun
        (qq34 : Reidx qq21.stage) (qq35 : (i : ShelfModel.Sample) → Port (qq5 (qq17.run (qq21.run (qq34.run i)))) (Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run i)))) * jScale u s none)))) (qq36 : Rep qq34.stage p qq35) =>
        have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq6 qq17) qq21) qq34 :); have qq114 := (fun (qq39 : Reidx qq34.stage) (qq40 : (i : ShelfModel.Sample) → qq5 (qq17.run (qq21.run (qq34.run (qq39.run i)))))
        (qq41 : Rep qq39.stage y qq40) => have qq43 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _ (@Transfer.Prog.models_empty qq39.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq17) qq21) qq34) qq39)) :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq28 _ (fun i => upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * jScale u s none)) (@Transfer.Prog.models_empty qq39.stage) qq43 :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * L u ^ 2)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _
        (@Transfer.Prog.models_empty qq39.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq17) qq21) qq34) qq39)) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _ (fun i => upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) (@Transfer.Prog.models_empty qq39.stage) qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq7 _ (fun i =>
        qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))) (@Transfer.Prog.models_empty qq39.stage) (Rep.reidx qq38 qq39) :); have qq48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq46 :);
        have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq14 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))) qq47 qq48 :); have qq50 := (Rep.reidx
        (@Rep.reidx _ qq20 _ q _ (@Rep.reidx _ qq20 _ q qq18 qq19 qq21) qq34) qq39 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) qq20 _ q _ (fun i => qq18 (qq21.run (qq34.run (qq39.run i)))) qq49 qq50 :);
        have qq52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq7 qq14 q) _ qq51 :); have qq53 := (@Transfer.Prog.models_push qq39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq7 qq14)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq14) (hpGet q) (fun i => ⟨⟨PUnit.unit, qq5
        (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq18 (qq21.run (qq34.run (qq39.run i)))).get) qq49 qq52 :);
        have qq54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq7 _ x _ (fun i => qq22 (qq34.run (qq39.run i))) qq53 (Rep.reidx (Rep.reidx qq23 qq34) qq39) :); have qq55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq14
        (hpGet q) x) _ qq54 :); have qq57 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq56 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq11) (ieval (hpGet q) x) (fun i =>
        ⟨PUnit.unit, upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))⟩) (fun i => (qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq22 (qq34.run (qq39.run i)))) qq46 qq55 :);
        have qq58 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq11 (ieval (hpGet q) x)) _ qq57 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq42 _ (fun i => ((qq18 (qq21.run (qq34.run (qq39.run i)))).get
        (qq22 (qq34.run (qq39.run i)))).val) qq44 qq58 :); have qq60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat qq28 qq42) _ qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (qq28 + qq42) _ (fun i => upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none) + ((qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq22 (qq34.run (qq39.run i)))).val)
        (@Transfer.Prog.models_empty qq39.stage) qq60 :); have qq64 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq7 qq31 p) _ (@Transfer.Prog.models_push _ _ _ qq37 _ p _ _ (@Transfer.Prog.models_push _ _ _ _ _ qq31 _ _ qq47
        (@Transfer.Prog.rep_readType _ _ _ _ _ qq44)) (@Rep.reidx _ qq37 _ p qq35 qq36 qq39)) :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq31 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq17.run
        (qq21.run (qq34.run (qq39.run i))))) * jScale u s none))) qq47 (@Transfer.Prog.rep_readType _ _ _ _ _ qq44) :); have qq67 := (@Transfer.Prog.models_push qq39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq65
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq31) (hpGet p) (fun i => ⟨⟨PUnit.unit, qq5
        (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none))⟩) (fun i => (qq35 (qq39.run i)).get) qq66 qq64 :); have qq68 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) qq7 _ x _ (fun i => qq22 (qq34.run (qq39.run i))) qq67 (Rep.reidx (Rep.reidx qq23 qq34) qq39) :); have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq31 (hpGet p) x) _ qq68 :);
        have qq70 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq31 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq28) (ieval (hpGet p) x) (fun i => ⟨PUnit.unit, upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none)⟩) (fun i => (qq35 (qq39.run i)).get (qq22 (qq34.run (qq39.run i)))) qq44 qq69 :); have qq71 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq28
        (ieval (hpGet p) x)) _ qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq62 _ (fun i => ((qq35 (qq39.run i)).get (qq22 (qq34.run (qq39.run i)))).val) (@Transfer.Prog.models_empty qq39.stage) qq71 :);
        have qq73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq7 _ y _ qq40 qq53 qq41 :); have qq74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq14 (hpGet q) y) _ qq73 :);
        have qq75 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) qq56 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq11) (ieval (hpGet q) y) (fun i => ⟨PUnit.unit, upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))⟩) (fun i => (qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq40 i)) qq46 qq74 :); have qq76 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq11
        (ieval (hpGet q) y)) _ qq75 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq63 _ (fun i => ((qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq40 i)).val) qq72 qq76 :);
        have qq78 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat qq62 qq63) _ qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (qq62 + qq63) _ (fun i => ((qq35 (qq39.run i)).get (qq22
        (qq34.run (qq39.run i)))).val + ((qq18 (qq21.run (qq34.run (qq39.run i)))).get (qq40 i)).val) qq61 qq78 :); have qq80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq79 :); have qq83 := (Transfer.Prog.rep_read _ _ _ _ _
        (@bucket._proof_1 _ qqi1 qq11) _ qq46 :); have qq84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq56 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * (s * L u ^ 2)))) qq47 qq48 :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) qq84 (@Transfer.tr_std qq39.stage Type (Fin N)) :);
        have qq86 := (@Transfer.Prog.models_push qq39.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq56 (fixed (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq56) (fixed
        (Fin N))) qq81 (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))⟩, Fin N⟩) (fun i => bucketStd N (upDy (Nat.cast
        (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))) qq85 qq83 :); have qq87 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 qq7 qq56 q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq84 qq50) :);
        have qq88 := (@Transfer.Prog.models_push qq39.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr qq7 qq56) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq56 (fixed (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq56) (fixed (Fin N))) qq81) (hpGet q) (fun i => ⟨⟨⟨⟨PUnit.unit, qq5
        (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))⟩, Fin N⟩, bucketStd N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq18 (qq21.run (qq34.run (qq39.run i)))).get) qq86 qq87 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq24 _ (fun i => qq5 (qq17.run
        (qq21.run (qq34.run (qq39.run i))))) (@Transfer.Prog.models_empty qq39.stage) (Rep.reidx qq38 qq39) :); have qq91 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) (Arr qq24 (fixed (Fin N)))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq24) qq89 (fun i => ⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩) (fun i => bucketStd N (upDy (Nat.cast (qq2 (qq17.run
        (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq18 (qq21.run (qq34.run (qq39.run i)))).get) qq90 (Transfer.Prog.rep_read _ _ _ _ _ qq82 _ qq88) :); have qq92 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) qq24 _ y _ qq40 qq91 qq41 :); have qq93 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | a - C0 ≤ tilt N i}) _ _ qq92 :); have qq98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ledgeBins._proof_1 _ qqi1 qq28 qq11) _
        (@Transfer.Prog.models_push _ _ _ _ _ qq11 _ _ qq44 qq45) :); have qq99 := (@Transfer.tr_std qq39.stage Type (Option (Fin N)) :); have qq100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Option
        (Fin N))) _ (fun i => Option (Fin N)) qq66 qq99 :); have qq101 := (@Transfer.Prog.models_push qq39.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq31 (fixed (Option (Fin N))))
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq31) (fixed (Option (Fin N)))) qq94 (fun i => ⟨⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * jScale u s none))⟩, Option (Fin N)⟩) (fun i => ledgeBin N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))) qq100 qq98 :); have qq102 := (@Transfer.Prog.models_push qq39.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) qq65 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr qq31 (fixed (Option
        (Fin N)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq7) qq31) (fixed (Option (Fin N)))) qq94) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, Fin (upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * jScale u s none))⟩, Option (Fin N)⟩, ledgeBin N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2)))⟩) (fun i => (qq35
        (qq39.run i)).get) qq101 qq64 :); have qq103 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) (Arr qq24 (fixed (Option (Fin N)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty qq24) qq95 (fun i => ⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩) (fun i => ledgeBin N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq35 (qq39.run i)).get) qq90 (Transfer.Prog.rep_read _ _ _ _ _ qq97 _ qq102) :); have qq104 := (@Transfer.Prog.models_push qq39.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N)))
        (fun ρ => ρ.1.2 → Fin N) (Arr qq24 (fixed (Fin N))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) (Arr qq24 (fixed (Option (Fin N)))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty qq24) qq95) qq89 (fun i => ⟨⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩, ledgeBin N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run
        (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq35 (qq39.run i)).get⟩) (fun i => bucketStd N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq18 (qq21.run (qq34.run (qq39.run i)))).get) qq103
        (Transfer.Prog.rep_read _ _ _ _ _ qq82 _ qq88) :); have qq105 := (@Transfer.Prog.models_push qq39.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N) × Fin N) (Arr qq24 (fixed (Option (Fin N) × Fin N)))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq24) (pairBins qq95 qq89) (fun i => ⟨PUnit.unit, qq5 (qq17.run (qq21.run (qq34.run (qq39.run i))))⟩) (fun i x => ((ledgeBin N (upDy
        (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq35 (qq39.run i)).get) x, (bucketStd N (upDy (Nat.cast (qq2 (qq17.run (qq21.run (qq34.run (qq39.run i))))) * (s * L u ^ 2))) ∘ (qq18 (qq21.run
        (qq34.run (qq39.run i)))).get) x)) qq90 (Transfer.Prog.rep_read _ _ _ _ _ qq96 _ qq104) :); have qq106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) qq24 _ x _ (fun i => qq22 (qq34.run (qq39.run i))) qq105 (Rep.reidx
        (Rep.reidx qq23 qq34) qq39) :); have qq107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ {i | a - skid N ≤ ledge N i.1 + tilt N i.2}) _ _ qq106 :); have qq108 := (Transfer.tr_arrow _ _ _ _ qq80
        (Transfer.tr_arrow _ _ _ _ qq93 qq107) :); have qq112 := (fun (qq109 : ShelfModel.Sample) => let qq110 := (qq21.run (qq34.run (qq39.run qq109)) :); (qqq0 (qq2 (qq17.run qq110)) (qq5 (qq17.run qq110)) (qq18 qq110) (qq22 (qq34.run
        (qq39.run qq109))) (qq35 (qq39.run qq109)) (qq40 qq109) :) :); (Transfer.doneBase qq39.stage _ (Transfer.finish _ _ qq108 qq112) :) :); (Transfer.discharge _ _ _ _ _ qq38 qq114 :) :);
        (Transfer.discharge _ _ qq37 _ _ qq33 qq115 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx qq6 qq17) qq116 :) :); (Transfer.discharge _ _ qq20 _ _ qq16 qq118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1
        (Type 1) Type) qq119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq121 :)
      exact Transfer.doneClose _ _ qq123); clear x y he p q; intro capture capture q x p y)
  intro h hy
  exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp hy).trans (overflow_boundV N _ _ _ h))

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
      let q25 := (ActDataV.script D).S
      let q36 := Arr q8 q15
      let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q15
      let q46 := fixed (Option (Fin N))
      let q47 := k u q4 s
      let q48 := ledgeBins N q12 q47
      let q58 := Arr q15 q46
      let q59 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 q37 q46
      have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => upDy (Nat.cast (q2 i) * jScale u s none))
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q79 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q8 q5) => have q9 := (Transfer.Prog.models_push _
        (fun ρ => Type) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q15 _ (fun i => Fin (upDy (Nat.cast (q2 i) * jScale u s none))) q9 q14 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q78 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Port (q5 (q18.run i)) (Fin (upDy (Nat.cast (q2 (q18.run i)) * jScale u s none))))
        (q20 : Rep q18.stage p q19) => have q76 := (fun (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q5 (q18.run (q22.run i))) (q24 : Rep q22.stage x q23) => have q74 := (fun (q26 : Reidx q22.stage)
        (q27 : (i : ShelfModel.Sample) → q5 (q18.run (q22.run (q26.run i)))) (q28 : Rep q26.stage y q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q18.run (q22.run (q26.run i))))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q22) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q18.run (q22.run (q26.run i))))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q22) q26) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ q30 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => upDy (Nat.cast (q2 (q18.run (q22.run (q26.run i)))) * jScale u s none)) (@Transfer.Prog.models_empty q26.stage) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q15 _ (fun i => Fin (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run i)))) * jScale u s none))) q29 q33 :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q8 q15 p) _ (@Transfer.Prog.models_push _ _ _ q21 _ p _ _ q34 (@Rep.reidx _ q21 _ p _ (@Rep.reidx _ q21 _ p q19 q20 q22) q26)) :);
        have q38 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q36 q37 (hpGet p) (fun i => ⟨⟨PUnit.unit, q5 (q18.run (q22.run (q26.run i)))⟩, Fin (upDy (Nat.cast (q2 (q18.run (q22.run
        (q26.run i)))) * jScale u s none))⟩) (fun i => (q19 (q22.run (q26.run i))).get) q34 q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ x _ (fun i => q23 (q26.run i)) q38 (Rep.reidx q24 q26) :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q15 (hpGet p) x) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _ q27 q38 q28 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q8 q15 (hpGet p) y) _ q41 :); have q43 := (Transfer.tr_eq _ _ (ieval (hpGet p) x) (ieval (hpGet p) y) _ _ q40 q42 :); have q73 := (fun (q44 : Reidx q26.stage) (q45 : ∀ (i : ShelfModel.Sample), (q19 (q22.run (q26.run
        (q44.run i)))).get (q23 (q26.run (q44.run i))) = (q19 (q22.run (q26.run (q44.run i)))).get (q27 (q44.run i))) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => upDy (Nat.cast (q2 (q18.run (q22.run
        (q26.run (q44.run i))))) * jScale u s none)) (@Transfer.Prog.models_empty q44.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q22) q26) q44))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q18) q22) q26) q44 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q18.run (q22.run (q26.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q51 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q15 _ (fun i => Fin (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * jScale u s none))) q52 q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ q46 _ (fun i => Option (Fin N)) q53 (@Transfer.tr_std q44.stage Type (Option (Fin N))) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2)) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q18) q22) q26) q44)) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i =>
        upDy (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * (s * L u ^ 2))) q49 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ledgeBins._proof_1 _ qi1 q12 q47) _ q56 :);
        have q60 := (@Transfer.Prog.models_push q44.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q58 q59 q48 (fun i => ⟨⟨⟨PUnit.unit, q5 (q18.run (q22.run (q26.run (q44.run i))))⟩, Fin (upDy (Nat.cast (q2
        (q18.run (q22.run (q26.run (q44.run i))))) * jScale u s none))⟩, Option (Fin N)⟩) (fun i => ledgeBin N (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * (s * L u ^ 2)))) q54 q57 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q21 _ p _ (fun i => q19 (q22.run (q26.run (q44.run i)))) q53 (@Rep.reidx _ q21 _ p _ (@Rep.reidx _ q21 _ p _ (@Rep.reidx _ q21 _ p q19 q20 q22) q26) q44) :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q8 q15 p) _ q61 :); have q63 := (@Transfer.Prog.models_push q44.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.1.2 → ρ.1.1.2) q36 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q58 q59 q48) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q18.run (q22.run (q26.run (q44.run i))))⟩, Fin (upDy
        (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * jScale u s none))⟩, Option (Fin N)⟩, ledgeBin N (upDy (Nat.cast (q2 (q18.run (q22.run (q26.run (q44.run i))))) * (s * L u ^ 2)))⟩) (fun i => (q19 (q22.run (q26.run
        (q44.run i)))).get) q60 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q8 q15 q46 q48 (hpGet p)) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q25 _ (fun i => q5 (q18.run (q22.run
        (q26.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q51 :); have q66 := (@Transfer.Prog.models_push q44.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) (Arr q25 q46)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q25) (icomp q48 (hpGet p)) (fun i => ⟨PUnit.unit, q5 (q18.run (q22.run (q26.run (q44.run i))))⟩) (fun i => ledgeBin N (upDy (Nat.cast (q2 (q18.run (q22.run
        (q26.run (q44.run i))))) * (s * L u ^ 2))) ∘ (q19 (q22.run (q26.run (q44.run i)))).get) q65 q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q25 _ y _ (fun i => q27 (q44.run i)) q66 (Rep.reidx q28 q44) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q25 _ x _ (fun i => q23 (q26.run (q44.run i))) q67 (Rep.reidx (Rep.reidx q24 q26) q44) :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ledge N
        (ρ.1.1.2 ρ.1.2) ≤ ledge N (ρ.1.1.2 ρ.2)) _ _ q68 :); have q71 := (fun (q70 : ShelfModel.Sample) => q0 _ _ _ _ _ (q45 q70) :); (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q69 q71) :) :);
        (Transfer.dischargeProof _ _ _ h _ q43 q73 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q18) q22) q74 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q18) q76 :) :); (Transfer.discharge _ _ q21 _ _ q17 q78 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :)
      exact Transfer.doneClose _ _ q83); clear x y he p h; intro capture capture p x y h)
  simp [h]

lemma warp_rail (hf : f.Rat D.n) (ht : TriV W f)
    (hd : ∀ x y g, f.coeff x y g ≠ 0 → W.fl x = W.fl y) :
    warp (t.act f) (W.rail t N) = W.rail t N := by
  rw [rail, warp_cadd, ht.offset hf, warp_eq (stable_shelf t N hf hd)]

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
