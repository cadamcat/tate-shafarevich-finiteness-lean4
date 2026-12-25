-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Recode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

/-- Field overheads absorbed when working over a single fixed field. -/
def lint (K : Type) [Field K] [NumberField K] := 2 * (dimℚ K + rdLog K + HR.rad K)

theorem lint_bound (K : Type) [Field K] [NumberField K] :
    2 ≤ lint K ∧ 2 * dimℚ K ≤ lint K ∧
    2 * rdLog K ≤ lint K ∧ 2 * HR.rad K ≤ lint K := by
  unfold lint; exact ⟨by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q3 := @NumberField.to_charZero _ _ qi2
                          have q9 := fun (q1 : ¬2 ≤ 2 * (Nat.cast (finrank ℚ K) + rdLog K + HR.rad K)) => have q4 : (1 : ℝ) ≤ (HR.rad K) := ((@HR.one_le_rad _ _ qi2) :); have q5 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
                            have q6 : ((2 * (Nat.cast (finrank ℚ K) + rdLog K + HR.rad K)) : ℝ) < 2 := ((not_le.mp q1) :); have q7 : (1 : ℝ) ≤ (Nat.cast (finrank ℚ K)) := ((@deg_one _ _ qi2) :);
                            (lt_irrefl _ (by linear_combination q4 + q5 + (1 / 2) * q6 + q7 : (0 : ℝ) < 0) :)
                          exact Classical.byContradiction q9),by (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1 qi2
                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  have q3 := @NumberField.to_charZero _ _ qi2
                                                                  have q8 := fun (q1 : ¬2 * Nat.cast (finrank ℚ K) ≤ 2 * (Nat.cast (finrank ℚ K) + rdLog K + HR.rad K)) => have q4 : (1 : ℝ) ≤ (HR.rad K) := ((@HR.one_le_rad _ _ qi2) :);
                                                                    have q5 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
                                                                    have q6 : ((2 * (Nat.cast (finrank ℚ K) + rdLog K + HR.rad K)) : ℝ) < (2 * Nat.cast (finrank ℚ K)) := ((not_le.mp q1) :);
                                                                    (lt_irrefl _ (by linear_combination q4 + q5 + (1 / 2) * q6 : (0 : ℝ) < 0) :)
                                                                  exact Classical.byContradiction q8),by (set_option backward.isDefEq.respectTransparency false in
                                                                                                          rename_i qi1 qi2
                                                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                          have q3 := @NumberField.to_charZero _ _ qi2
                                                                                                          have q8 := fun (q1 : ¬2 * rdLog K ≤ 2 * (Nat.cast (finrank ℚ K) + rdLog K + HR.rad K)) =>
                                                                                                            have q4 : (1 : ℝ) ≤ (HR.rad K) := ((@HR.one_le_rad _ _ qi2) :);
                                                                                                            have q5 : ((2 * (Nat.cast (finrank ℚ K) + rdLog K + HR.rad K)) : ℝ) < (2 * rdLog K) := ((not_le.mp q1) :);
                                                                                                            have q6 : (1 : ℝ) ≤ (Nat.cast (finrank ℚ K)) := ((@deg_one _ _ qi2) :);
                                                                                                            (lt_irrefl _ (by linear_combination q4 + (1 / 2) * q5 + q6 : (0 : ℝ) < 0) :)
                                                                                                          exact Classical.byContradiction q8),by 
                                                                                                         (set_option backward.isDefEq.respectTransparency false in
                                                                                                          rename_i qi1 qi2
                                                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                          have q3 := @NumberField.to_charZero _ _ qi2
                                                                                                          have q8 := fun (q1 : ¬2 * HR.rad K ≤ 2 * (Nat.cast (finrank ℚ K) + rdLog K + HR.rad K)) =>
                                                                                                            have q4 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
                                                                                                            have q5 : ((2 * (Nat.cast (finrank ℚ K) + rdLog K + HR.rad K)) : ℝ) < (2 * HR.rad K) := ((not_le.mp q1) :);
                                                                                                            have q6 : (1 : ℝ) ≤ (Nat.cast (finrank ℚ K)) := ((@deg_one _ _ qi2) :);
                                                                                                            (lt_irrefl _ (by linear_combination q4 + (1 / 2) * q5 + q6 : (0 : ℝ) < 0) :)
                                                                                                          exact Classical.byContradiction q8)⟩

namespace Payload

variable {C D : ℝ} (pc : 1 ≤ C)
    (pd : C + 8 * lint K + C * lint K ^ 6 ≤ D)
include pc pd

theorem absorb {m : ℕ} (pos : 0 < m)
    {ℓ : ℝ} (l : 0 < ℓ) (r : ℓ ≤ 1) (w : ℝ) {g : ℝ} :
    load K C ℓ m (w+lint K) (lint K * g) ≤
    w + m * (D * log (2/ℓ)) + D * g^6 / ℓ := by
  have val : C * lint K^6 ≤ D := by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 qi2
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q6 := fun (q1 : (¬C * lint K ^ 6 ≤ D :)) => have q3 : (2 : ℝ) ≤ (lint K) := ((And.left (@lint_bound _ _ qi2)) :); have q4 : (D : ℝ) < (C * lint K ^ 6 :) := ((not_le.mp q1) :);
                                       (lt_irrefl _ (by linear_combination q3 + (1 / 8) * pc + (1 / 8) * pd + (1 / 8) * q4 : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction q6)
  rw [load,mul_pow,←mul_assoc C]

  refine add_le_add ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right val
    (by positivity)) l.le)
  have step : C + 8*lint K ≤ D := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                      let q3 := lint K
                                      let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      let q6 := Cash.Proof.pre C 1 (Cash.Proof.pre q3 6 Cash.Proof.eps)
                                      let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                      have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q3 6 Cash.Proof.eps)
                                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q8) rfl
                                      let q11 := Cash.Proof.pre C 1 Cash.Proof.eps
                                      let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                      have q13 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q14 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q5 q12)
                                      have q15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                      have q16 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q17 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q19 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q20 := Cash.Proof.both _ _ _ _ _ _ _ q13 q19 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ C _ q12 _ _ (@Cash.Proof.normAtom ℝ _ C) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q16)
                                        (@Cash.Proof.ajs ℝ _ q12 _)) pc
                                      have q22 := Cash.L.negD _ _ 6 q18 (Cash.L.negD _ _ 5 q20 (Cash.L.packD _ _ q21))
                                      have q24 := fun (q10 : Cash.L.D q12 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q12) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q14
                                        (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q10 q15 q22 (@Cash.L.topD ℝ _ _) rfl
                                      have q25 := Cash.Proof.preB q3 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                      have q28 := fun (q4 : Cash.L.D q7 2) => Cash.L.Product.conflict _ _ _ q9 _ 5 _ (Cash.L.refute _ _ q24) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q26)) q4 rfl
                                      have q29 := @Cash.L.unpackD ℝ q5 q7 Cash.Proof.Kind.ge (Cash.L.refute _ _ q28)
                                      let q30 := Cash.Proof.pre D 1 Cash.Proof.eps
                                      have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q5 q30) rfl
                                      let q32 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                      have q33 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q32) rfl
                                      have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                      have q35 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj ℝ _ _ _)
                                      have q36 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨1, 0, 7⟩ q11)) (Cash.Proof.leaf ⟨0, 1, 7⟩ q30)
                                      have q37 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q32) rfl
                                      have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 8) (@Cash.Proof.normAtom ℝ q5 q3) q37
                                      have q39 := @Cash.Proof.ajs ℝ q5 q12 (Cash.Proof.leaf ⟨8, 0, 0⟩ q32)
                                      have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) q38 q39
                                      have q41 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 D) q41
                                      have q43 := Cash.Proof.normSub _ _ _ _ _ q40 q42 (@Cash.Proof.aj ℝ _ _ _)
                                      have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q30) rfl
                                      have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q32) rfl
                                      have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                      have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ _ _ q12)
                                      have q51 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q32) q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                                      have q53 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
                                      have q54 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q55 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                                      have q56 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                                      have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q58 := Cash.Proof.both _ _ _ _ _ _ _ q54 q57 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q59 := Cash.Proof.both _ _ _ _ _ _ _ q58 q53 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                      have q61 := Cash.Proof.mulL _ _ _ _ _ _ q34 q60 (@Cash.Proof.aj ℝ _ _ _)
                                      have q62 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ q11) (Cash.Proof.leaf ⟨1, 0, 7⟩ q6))
                                      have q63 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q33 q61 q62) q31 (@Cash.Proof.aj ℝ _ _ _)
                                      have q64 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                      have q65 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q66 := Cash.Proof.both _ _ _ _ _ _ _ q17 q65 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q67 := Cash.Proof.both _ _ _ _ _ _ _ q64 q66 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q68 := Cash.Proof.both _ _ _ _ _ _ _ q67 q41 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q69 := Cash.Proof.preB q3 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                      have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                      have q71 := Cash.Proof.powSucc _ _ _ _ _ (@Cash.Proof.powDouble ℝ _ q3 1 _ _ (@Cash.Proof.normPowOne ℝ _ q3 _ (@Cash.Proof.normAtom ℝ q5 q3)) (@Cash.Proof.mLeaf ℝ _ q32 q32 _ _ _ _
                                        (@Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)) rfl)) (@Cash.Proof.normAtom ℝ q5 q3) q70
                                      have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) (Cash.Proof.powDouble _ _ _ _ q71 q26) q9
                                      have q73 := Cash.Proof.normAdd _ _ _ _ _ q40 q72 (@Cash.Proof.left1 ℝ _ _ q12 q7 _ _ (@Cash.Proof.aj ℝ _ q12 q7) (@Cash.Proof.aj ℝ _ _ _))
                                      have q74 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                      have q75 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q76 := Cash.Proof.both _ _ _ _ _ _ _ q19 q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q77 := Cash.Proof.both _ _ _ _ _ _ _ q74 q76 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                      have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) (Cash.Proof.normNeg _ _ _ q73 q77) (@Cash.Proof.ajs ℝ _ _ _)
                                      have q79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q78 pd
                                      have q80 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 7⟩) rfl) q63 (Cash.L.negD _ _ 5 q68 (Cash.L.packD _ _ q79))
                                      have q81 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ q11) (Cash.Proof.leaf ⟨0, 1, 7⟩ q6))) (Cash.Proof.leaf
                                        ⟨1, 0, 7⟩ q30)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q59 q80)
                                      have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q30) rfl
                                      have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q5 q32) rfl
                                      have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                      have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                      have q86 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ _ _ _)
                                      have q87 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 8, 0⟩ q32) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6))
                                      have q88 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q32) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
                                      have q89 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q83 q86 q87) q82 q88
                                      have q90 := Cash.Proof.hmul _ _ _ _ _ q81 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) q89
                                      have q91 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q92 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                      have q93 := Cash.Proof.both _ _ _ _ _ _ _ q74 (Cash.Proof.right0 _ _ _ _ _ q19 q92) q92
                                      have q94 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                      have q97 := fun (q1 : ¬C + 8 * q3 ≤ D) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (Cash.Proof.negLE _ _ _ q1) :); have q45 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5
                                        (⟨1, 0, 7⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q35 q31 q36) (Cash.L.packD _ _ q44) :); have q46 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
                                        (Cash.Proof.leaf ⟨1, 0, 7⟩ q11)) (Cash.Proof.leaf ⟨0, 1, 7⟩ q30)) Cash.Proof.Kind.gt q45 :); have q52 := (Cash.Proof.hmul _ _ _ _ _ q46 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl)
                                        (Cash.Proof.mulL _ _ _ _ _ _ q50 q47 q51) :); have q95 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q52 q90 (Cash.Proof.both _ _ _ _ _ _ _ q93 q91 q94) :);
                                        have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q95 q75 :); (Cash.Proof.hfalse q96 :)
                                      exact Classical.byContradiction q97)
  have rebate : discFactor m * (rdLog K/2) + C * log (2/ℓ) + lint K ≤ D * log (2/ℓ) := by
    have a : 1/2 ≤ log (2/ℓ) := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let q4 := Cash.Proof.pre (log ℓ) 1 Cash.Proof.eps
                                    have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                    have q8 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 ℓ) (@Cash.Proof.normAtom ℝ q3 (log ℓ))
                                    have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q10 := Cash.Proof.pre ℓ 1 Cash.Proof.eps
                                    have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                    have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q13 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                    have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ℓ) q12 q13
                                    have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 l
                                    have q16 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                    have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q18 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q20 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ℓ) q20
                                    have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                    have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q21 q22
                                    have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 r
                                    have q26 := fun (q6 : Cash.L.D q7 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q9 q11) (@Cash.Proof.azr ℝ q3 q7) 1 _ 6 _
                                      (Cash.L.packD _ _ q15) q16 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q24)) q6 rfl
                                    have q27 := @Cash.L.unpackD ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q5 (Cash.L.refute _ _ q26))
                                    have q28 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                    have q29 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                    have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q31 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                    have q32 := Cash.L.log2Upper _ _ q29 (Cash.Proof.left1 _ _ _ _ _ q30 q31)
                                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q34 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                    have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q34 rfl
                                    have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
                                    have q37 := Cash.L.posScaleD _ _ _ 1 q28 q36 (Cash.L.packD _ _ q32)
                                    have q38 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q37
                                    have q39 := @Cash.Proof.hpos ℝ q3 (⟨669397125367121, 0, 49999999⟩) rfl
                                    have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨669397125367121, 0, 49999999⟩) (⟨669397125367121, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨669397125367121, 0, 49999999⟩) (⟨0, 19314718, 0⟩) q34 rfl
                                    have q42 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ _ _ _)
                                    have q43 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                    have q44 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                    have q45 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                    have q46 := Cash.L.log2Lower _ _ q29 (Cash.Proof.left0 _ _ _ _ _ q44 q45)
                                    have q47 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q48 := Cash.Proof.both _ _ _ _ _ _ _ q44 q47 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q49 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q34 rfl
                                    have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ _ _ _)
                                    have q52 := Cash.L.posScaleD _ _ _ 2 q43 q51 (Cash.L.negD _ _ 1 q48 (Cash.L.packD _ _ q46))
                                    have q53 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                    have q54 := Cash.Proof.both _ _ _ _ _ _ _ q17 q53 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q55 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q54 q52)
                                    have q56 := @Cash.Proof.hpos ℝ q3 (⟨669397150367121, 0, 49999999⟩) rfl
                                    have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨669397150367121, 0, 49999999⟩) (⟨0, 669397150367121, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q58 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨669397150367121, 0, 49999999⟩) (⟨19314719, 0, 0⟩) q34 rfl
                                    have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ _ _ _)
                                    have q60 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨669397125367121, 0, 49999999⟩) (⟨0, 669397150367121, 49999999⟩) (⟨0, 1, 1⟩) rfl
                                    have q61 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 19314718, 0⟩) (⟨19314719, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q62 := Cash.Proof.both _ _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ _ _ _)
                                    have q63 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q38 q39 q42) (Cash.Proof.hmul _ _ _ _ _ q55 q56 q59) q62
                                    let q65 := Cash.Proof.pre (log (2 / ℓ)) 1 Cash.Proof.eps
                                    let q66 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                      (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps)))
                                    have q67 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                    have q68 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q67 rfl
                                    have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (ℓ⁻¹)) q68
                                    have q70 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 2 ℓ) q69) (@Cash.Proof.normAtom ℝ q3 (log (2 / ℓ)))
                                    have q71 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ℓ) (@Cash.Proof.normAtom ℝ q3 ℓ) (@Cash.Proof.normAtom ℝ q3 (ℓ⁻¹))
                                    have q72 := Cash.L.linkGiven _ _ _ q71 (@Cash.Proof.normAtom ℝ q3 (log ℓ⁻¹))
                                    have q73 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                      (log ℓ⁻¹) 1 Cash.Proof.eps))
                                    have q74 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q75 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                    have q76 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                    have q77 := Cash.Proof.both _ _ _ _ _ _ _ q30 (Cash.Proof.left1 _ _ _ _ _ q74 q75) q76
                                    have q78 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q29 q72 q70 q68 q73 q77
                                    have q79 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                    have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q79 rfl
                                    let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ℓ⁻¹ 1 Cash.Proof.eps)
                                    have q83 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 ℓ))
                                    have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (ℓ⁻¹)) q85 (@Cash.Proof.azr ℝ q3 q82)
                                    have q91 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                    have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q21 q91
                                    have q95 := fun (q90 : ℓ ≤ 0) => have q93 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 q90 :); have q94 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q93) (Cash.L.negD _ _ 1 q20
                                      (Cash.L.packD _ _ q15)) :); (Cash.L.botD _ q94 :)
                                    have q96 := fun (q81 : Cash.L.D q82 6) => have q89 := (fun (q84 : 0 < ℓ⁻¹) => have q87 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q86 q84 :); have q88 := (Cash.L.intersect _ 1 _
                                      (Cash.L.packD _ _ q87) q81 :); (Cash.L.botD _ q88 :) :); (Or.elim (And.left q83) q89 q95 :)
                                    have q97 := @Cash.L.weaken ℝ _ q82 1 3 rfl (Cash.L.refute _ _ q96)
                                    have q98 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q80 q97
                                    have q99 := @Cash.Proof.cLeaf ℝ q3 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q100 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q102 := Cash.Proof.both _ _ _ _ _ _ _ q47 q101 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q104 := fun (q64 : Cash.L.D q66 3) => Cash.L.orClash _ _ _ _ q78 q98 (Cash.L.negD _ _ _ q102 q64)
                                    have q105 := @Cash.L.unpackD ℝ q3 q66 Cash.Proof.Kind.eq (Cash.L.refute _ _ q104)
                                    have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                                    have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q65) rfl
                                    have q108 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps)
                                    have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q108 rfl
                                    have q110 := Cash.Proof.mulL _ _ _ _ _ _ q107 q109 (@Cash.Proof.aj ℝ _ _ _)
                                    have q111 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                      (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps)))
                                    have q112 := Cash.Proof.heqMul _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q106 q110 q111)
                                    have q113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q114 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q113
                                    have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q116 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q114 q115
                                    have q117 := @Cash.Proof.cLeaf ℝ q3 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (2 / ℓ))) q117
                                    have q119 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                    have q120 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q116) q118 q119
                                    have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                    have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q65) rfl
                                    have q124 := Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@Cash.Proof.aj ℝ _ _ _)
                                    have q128 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ q3 (log ℓ)) q5) (@Cash.Proof.normNeg ℝ _ _ _ _
                                      (@Cash.Proof.normAtom ℝ q3 (log ℓ⁻¹)) q100) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv ℓ)))
                                    have q129 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ q7 _ _ _ q74 (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q128)
                                    have q130 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log ℓ⁻¹) 1 Cash.Proof.eps)) q7) Cash.Proof.Kind.eq q129
                                    have q132 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps)
                                    have q133 := Cash.Proof.both _ _ _ _ _ _ _ q117 (@Cash.Proof.right0 ℝ _ _ q7 _ _ q7 q74 (@Cash.Proof.azl ℝ _ q7)) (@Cash.Proof.azl ℝ q3 q7)
                                    have q134 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q7
                                    have q137 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q139 := fun (q1 : ¬1 / 2 ≤ log (2 / ℓ)) => have q121 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 (Cash.Proof.negLE _ _ _ q1) :); have q125 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3
                                      (⟨2, 0, 0⟩) rfl) q124 (Cash.L.packD _ _ q121) :); have q126 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                      ⟨0, 2, 0⟩ q65)) Cash.Proof.Kind.gt q125 :); have q127 := (Cash.Proof.hmul _ _ _ _ _ q126 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q115
                                      (@Cash.Proof.mLeaf ℝ _ q65 _ q65 _ _ _ (@Cash.Proof.epsR ℝ q3 q65) rfl) q119) :); have q131 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q127 q130 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                      (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q135 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q112 q131 (Cash.Proof.both _ _ _ _ _ _ _ q132 q133 q134) :);
                                      have q136 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q63 q135 (@Cash.Proof.right0 ℝ _ _ q7 _ _ q7 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q47
                                      (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 q7)) :); have q138 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q136 q137 :); (Cash.Proof.hfalse q138 :)
                                    exact Classical.byContradiction q139)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := And.left (And.right (And.right (@lint_bound _ _ qi2)))
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q12 := fun (q1 : ¬discFactor m * (rdLog K / 2) + C * log (2 / ℓ) + lint K ≤ D * log (2 / ℓ)) => have q3 : (2 : ℝ) ≤ (lint K) := ((And.left (@lint_bound _ _ qi2)) :); have q4 : (2 : ℝ) ≤ (lint K) := ((And.left
       (@lint_bound _ _ qi2)) :); have q5 : ((D * log (2 / ℓ)) : ℝ) < (discFactor m * (rdLog K / 2) + C * log (2 / ℓ) + lint K) := ((not_le.mp q1) :); have q7 : ((2 * rdLog K) : ℝ) ≤ (lint K) := (q6 :);
       have q9 : ((discFactor m) : ℝ) ≤ 4 := ((And.right (disc m)) :); have q10 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (sub_nonneg.mpr a)) + (1 / 16) * step + (1 / 4) * q4 + 2 * a + (1 / 8) * q5 + (1 / 8) * q7 + (1 / 8) * (mul_nonneg (sub_nonneg.mpr a)
                          (sub_nonneg.mpr step)) + (1 / 16) * (mul_nonneg (sub_nonneg.mpr q9) (sub_nonneg.mpr q10)) : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q12)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.cast_one ℝ instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q4 := congrFun' (@congrArg _ (ℝ → Prop) _ _ LE.le (Eq.symm q3)) (Nat.cast m)
   have q5 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
   have q6 := @FloorSemiring.instCharZero ℝ instRing.toSemiring partialOrder FloorRing.toFloorSemiring
   have q7 := @Nat.cast_le _ _ _ q5 Real.instZeroLEOneClass q6 1 m
   have q12 := fun (q1 : ¬w + lint K + Nat.cast m * (discFactor m * (rdLog K / 2) + C * log (2 / ℓ)) ≤ w + Nat.cast m * (D * log (2 / ℓ))) => have q8 : (1 : ℝ) ≤ (Nat.cast m) := ((cast (Eq.symm (Eq.trans q4 (propext q7))) pos) :);
     have q9 : (2 : ℝ) ≤ (lint K) := ((And.left (@lint_bound _ _ qi2)) :); have q10 : ((w + Nat.cast m * (D * log (2 / ℓ))) : ℝ) < (w + lint K + Nat.cast m * (discFactor m * (rdLog K / 2) + C * log (2 / ℓ))) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q8) (le_of_lt (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)) (add_nonneg (sub_nonneg.mpr rebate)
                        (sub_nonneg.mpr q9))))) + q10 + rebate : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q12)

theorem packets [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
    {ι : K →+* F} (root : Payload P ι C) (full : ∀ j : F →+* F, Payload P j C) :
    Packets P D := by
  have le : C ≤ D := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 _ _ _
                         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let q4 := lint K
                         let q5 := Cash.Proof.pre C 1 (Cash.Proof.pre q4 6 Cash.Proof.eps)
                         let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                         have q7 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q4 6 Cash.Proof.eps)
                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q7) rfl
                         let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)
                         have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q3 q10)
                         have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                         have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q15 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q18 := Cash.Proof.both _ _ _ _ _ _ _ q11 q17 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ C _ q10 _ _ (@Cash.Proof.normAtom ℝ _ C) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q14) (@Cash.Proof.ajs ℝ _ q10 _)) pc
                         have q20 := Cash.L.negD _ _ 6 q16 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q19))
                         have q22 := fun (q9 : Cash.L.D q10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q10) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q12
                           (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q9 q13 q20 (@Cash.L.topD ℝ _ _) rfl
                         have q23 := Cash.Proof.preB q4 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                         have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                         have q26 := fun (q2 : Cash.L.D q6 2) => Cash.L.Product.conflict _ _ _ q8 _ 5 _ (Cash.L.refute _ _ q22) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q24)) q2 rfl
                         have q27 := @Cash.L.unpackD ℝ q3 q6 Cash.Proof.Kind.ge (Cash.L.refute _ _ q26)
                         have q28 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                         have q29 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                         have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q31 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                         have q32 := Cash.L.log2Upper _ _ q29 (Cash.Proof.left1 _ _ _ _ _ q30 q31)
                         have q33 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q34 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                         have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q34 rfl
                         have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
                         have q37 := Cash.L.posScaleD _ _ _ 1 q28 q36 (Cash.L.packD _ _ q32)
                         have q38 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q37
                         have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1109035504, 0, 0⟩) (⟨1109035504, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1109035504, 0, 0⟩) (⟨0, 1600000000, 0⟩) q34 rfl
                         have q41 := Cash.Proof.mulL _ _ _ _ _ _ q39 q40 (@Cash.Proof.aj ℝ _ _ _)
                         have q42 := Cash.Proof.hmul _ _ _ _ _ q38 (@Cash.Proof.hpos ℝ q3 (⟨1109035504, 0, 0⟩) rfl) q41
                         have q43 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q43
                         have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q4) q44 (@Cash.Proof.ajs ℝ _ _ _)
                         have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 (And.left (@lint_bound _ _ qi2))
                         have q47 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         let q48 := Cash.Proof.pre q4 1 Cash.Proof.eps
                         have q49 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q50 := Cash.Proof.both _ _ _ _ _ _ _ q47 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q51 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q48) rfl
                         have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ _ _ _)
                         have q54 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q53 (Cash.L.negD _ _ 5 q50 (Cash.L.packD _ _ q46))
                         have q55 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                         have q56 := Cash.Proof.both _ _ _ _ _ _ _ q14 q55 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q57 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q48)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q56 q54)
                         have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨16, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q48) rfl
                         have q60 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ _ _ _)
                         have q61 := Cash.Proof.hmul _ _ _ _ _ q57 (@Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl) q60
                         have q62 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1109035504, 0, 0⟩) (⟨0, 16, 0⟩) (⟨1109035488, 0, 0⟩) rfl
                         have q63 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1109035488, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨8, 0, 0⟩ q48)
                         have q64 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1109035488, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨8, 0, 0⟩ q48)) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                         have q65 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q62 q63) q64
                         have q66 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q42 q61 q65
                         let q67 := Cash.Proof.pre D 1 Cash.Proof.eps
                         have q68 := @Cash.Proof.cLeaf ℝ q3 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q68
                         have q70 := @Cash.Proof.aj ℝ q3 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
                         have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q69 q70
                         have q73 := @Cash.Proof.cLeaf ℝ q3 q67 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
                         have q74 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                         have q75 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                         have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q77 := Cash.Proof.both _ _ _ _ _ _ _ q49 q76 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q78 := Cash.Proof.both _ _ _ _ _ _ _ q77 q73 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q79 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q48) rfl
                         have q80 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps)
                         have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q80 rfl
                         have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                         have q83 := Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@Cash.Proof.aj ℝ _ _ _)
                         have q84 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ q5))
                         have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q3 q67) rfl
                         have q86 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q79 q83 q84) q85 (@Cash.Proof.aj ℝ _ _ _)
                         have q87 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                         have q88 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q89 := Cash.Proof.both _ _ _ _ _ _ _ q15 q88 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q90 := Cash.Proof.both _ _ _ _ _ _ _ q87 q89 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q91 := Cash.Proof.both _ _ _ _ _ _ _ q90 q68 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q92 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q48) rfl
                         have q93 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 8) (@Cash.Proof.normAtom ℝ q3 q4) q92
                         have q94 := @Cash.Proof.ajs ℝ q3 q10 (Cash.Proof.leaf ⟨8, 0, 0⟩ q48)
                         have q95 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q93 q94
                         have q96 := Cash.Proof.preB q4 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                         have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                         have q98 := Cash.Proof.powSucc _ _ _ _ _ (@Cash.Proof.powDouble ℝ _ q4 1 _ _ (@Cash.Proof.normPowOne ℝ _ q4 _ (@Cash.Proof.normAtom ℝ q3 q4)) (@Cash.Proof.mLeaf ℝ _ q48 q48 _ _ _ _ (@Cash.Proof.preB ℝ _ q4 _ _ _ 1 1
                           (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)) rfl)) (@Cash.Proof.normAtom ℝ q3 q4) q97
                         have q99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) (Cash.Proof.powDouble _ _ _ _ q98 q24) q8
                         have q100 := Cash.Proof.normAdd _ _ _ _ _ q95 q99 (@Cash.Proof.left1 ℝ _ _ q10 q6 _ _ (@Cash.Proof.aj ℝ _ q10 q6) (@Cash.Proof.aj ℝ _ _ _))
                         have q101 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                         have q102 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q103 := Cash.Proof.both _ _ _ _ _ _ _ q17 q102 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q104 := Cash.Proof.both _ _ _ _ _ _ _ q101 q103 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) (Cash.Proof.normNeg _ _ _ q100 q104) (@Cash.Proof.ajs ℝ _ _ _)
                         have q106 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 pd
                         have q107 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 7⟩) rfl) q86 (Cash.L.negD _ _ 5 q91 (Cash.L.packD _ _ q106))
                         have q108 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q48) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 7⟩ q5)))
                           (Cash.Proof.leaf ⟨1, 0, 7⟩ q67)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q78 q107)
                         have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q67) rfl
                         have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q3 q48) rfl
                         have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
                         have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 7⟩) (⟨8, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                         have q113 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.aj ℝ _ _ _)
                         have q114 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 8, 0⟩ q48) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
                         have q115 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q48) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))) (Cash.Proof.leaf
                           ⟨1, 0, 0⟩ q67)
                         have q116 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q110 q113 q114) q109 q115
                         have q117 := Cash.Proof.hmul _ _ _ _ _ q108 (@Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl) q116
                         have q118 := @Cash.Proof.cLeaf ℝ q3 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q119 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                         have q120 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 8, 0⟩ q48) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                         have q121 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q17 q119) q120
                         have q122 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ q48) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
                         have q124 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1109035488, 0, 0⟩ Cash.Proof.eps)
                         have q125 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1109035488, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                         have q126 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q101 q124) q125
                         have q127 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1109035488, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                         have q129 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                         have q130 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                         have q131 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                         have q132 := Cash.L.log2Lower _ _ q29 (Cash.Proof.left0 _ _ _ _ _ q130 q131)
                         have q133 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q134 := Cash.Proof.both _ _ _ _ _ _ _ q130 q133 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q135 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q34 rfl
                         have q137 := Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@Cash.Proof.aj ℝ _ _ _)
                         have q138 := Cash.L.posScaleD _ _ _ 2 q129 q137 (Cash.L.negD _ _ 1 q134 (Cash.L.packD _ _ q132))
                         have q139 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                         have q140 := Cash.Proof.both _ _ _ _ _ _ _ q14 q139 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                         have q141 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q140 q138)
                         have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1109035488, 0, 0⟩) (⟨0, 1109035488, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                         have q143 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1109035488, 0, 0⟩) (⟨1600000000, 0, 0⟩) q34 rfl
                         have q144 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ _ _ _)
                         have q145 := Cash.Proof.hmul _ _ _ _ _ q141 (@Cash.Proof.hpos ℝ q3 (⟨1109035488, 0, 0⟩) rfl) q144
                         have q148 := fun (q1 : ¬C ≤ D) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q71 (Cash.Proof.negLE _ _ _ q1) :); have q123 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.L.unpackD _ _
                           (Cash.L.packD _ _ q72)) q117 (Cash.Proof.both _ _ _ _ _ _ _ q121 q118 q122) :); have q128 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q66 q123 (Cash.Proof.left0 _ _ _ _ _ q126 q127) :);
                           have q146 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q128 q145 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q119)
                           (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q146 q102 :); (Cash.Proof.hfalse q147 :)
                         exact Classical.byContradiction q148)
  constructor
  · intro j b r m pos w wide B ne small g h
    obtain ⟨x,t,u,e,c⟩ := full j b r m pos w wide B ne small g h
    have price : load F C b.ell m w g ≤ load F D b.ell m w g :=
      le_trans (le_add_of_nonneg_right (sub_nonneg.mpr le))
        (load_slack le b.ell_pos (ell_one b r) h)
    exact ⟨x,t,u,e,c.trans (mul_le_mul_of_nonneg_left price (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                 have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)
                                                                 have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q3) rfl
                                                                 have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                 have q6 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
                                                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q5 q6
                                                                 have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@Cash.Rules.natNonneg ℝ q2 m)
                                                                 have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                 have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps))
                                                                 have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Band.mu b)) q9 q10
                                                                 have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Band.mu_pos b)
                                                                 have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q2 (Band.mu b)) q4) q14
                                                                 have q16 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)))
                                                                 have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q15 q16
                                                                 have q20 := fun (q1 : ¬0 ≤ Nat.cast m * Band.mu b) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :);
                                                                   (Cash.L.Product.conflict _ _ _ q4 5 1 2 (Cash.L.packD _ _ q8) (Cash.L.packD _ _ q12) (Cash.L.negD _ _ 1 q13 (Cash.L.packD _ _ q18)) rfl :)
                                                                 exact Classical.byContradiction q20)))⟩
  intro b r m pos I _ v w nonneg B ne small g h
  obtain ⟨x,t,u,e,c⟩ := root b r m pos (w + lint K) (by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 qi2 _ _ _ _
                                                         let q2 := rexp (w + lint K)
                                                         let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         let q5 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                         let q6 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                                                         let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                         have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w + lint K)))
                                                         have q9 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q10 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q12 := Cash.Proof.both _ _ _ _ _ _ _ q11 q10 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q13 := Cash.Proof.both _ _ _ _ _ _ _ q9 q12 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q15 := fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q5 q7)) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q2 _ q7
                                                           (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                           (@Cash.Proof.left1 ℝ _ _ _ q7 _ _ (@Cash.Proof.left1 ℝ _ _ _ q7 _ _ (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) (Cash.L.packD _ _ q8)
                                                           (Cash.L.negD _ _ _ q13 q3)
                                                         let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                         have q17 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6))) Cash.Proof.Kind.ge
                                                           (Cash.L.negD _ _ _ q13 (Cash.L.refute _ _ q15))
                                                         have q18 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                         have q19 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                         have q20 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q21 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                         have q22 := Cash.L.log2Upper _ _ q19 (Cash.Proof.left1 _ _ _ _ _ q20 q21)
                                                         have q23 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                         have q24 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q24 rfl
                                                         have q26 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q27 := Cash.L.posScaleD _ _ _ 1 q18 q26 (Cash.L.packD _ _ q22)
                                                         have q28 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q27
                                                         have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨138629438, 0, 0⟩) (⟨138629438, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                         have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨138629438, 0, 0⟩) (⟨0, 200000000, 0⟩) q24 rfl
                                                         have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q32 := Cash.Proof.hmul _ _ _ _ _ q28 (@Cash.Proof.hpos ℝ q4 (⟨138629438, 0, 0⟩) rfl) q31
                                                         have q34 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
                                                         have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q34 rfl
                                                         have q36 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                         have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q36 (@Eq.refl Bool true)
                                                         have q38 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                         have q41 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                         have q42 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                         have q43 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                         have q44 := Cash.L.log2Lower _ _ q19 (Cash.Proof.left0 _ _ _ _ _ q42 q43)
                                                         have q45 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q46 := Cash.Proof.both _ _ _ _ _ _ _ q42 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q47 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                         have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q24 rfl
                                                         have q49 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q50 := Cash.L.posScaleD _ _ _ 2 q41 q49 (Cash.L.negD _ _ 1 q46 (Cash.L.packD _ _ q44))
                                                         have q51 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                         have q52 := Cash.Proof.both _ _ _ _ _ _ _ q9 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q53 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q52 q50)
                                                         have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨138629436, 0, 0⟩) (⟨0, 138629436, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                         have q55 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨138629436, 0, 0⟩) (⟨200000000, 0, 0⟩) q24 rfl
                                                         have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q57 := Cash.Proof.hmul _ _ _ _ _ q53 (@Cash.Proof.hpos ℝ q4 (⟨138629436, 0, 0⟩) rfl) q56
                                                         have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q59 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                                         have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) q58 q59
                                                         have q61 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q60 nonneg
                                                         have q62 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q57 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q61)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                           (@Cash.Proof.aj ℝ _ _ _))
                                                         have q63 := Cash.Proof.both _ _ _ _ _ _ _ q9 q11 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q65 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (log q2))
                                                         have q66 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q67 := Cash.Proof.left0 _ _ _ _ _ q66 (@Cash.Proof.azl ℝ q4 q16)
                                                         have q68 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                         let q71 := Cash.Proof.pre (lint K) 1 Cash.Proof.eps
                                                         have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                         have q74 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                         have q75 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q73 q74
                                                         have q76 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                         have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q76
                                                         have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (lint K)) q77 (@Cash.Proof.ajs ℝ _ _ _)
                                                         have q79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q78 (And.left (@lint_bound _ _ qi2))
                                                         have q80 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have q81 := @Cash.Proof.cLeaf ℝ q4 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q83 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                         have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q71) rfl
                                                         have q85 := Cash.Proof.mulL _ _ _ _ _ _ q83 q84 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q86 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q85 (Cash.L.negD _ _ 5 q82 (Cash.L.packD _ _ q79))
                                                         have q87 := @Cash.Proof.cLeaf ℝ q4 q71 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                         have q88 := Cash.Proof.both _ _ _ _ _ _ _ q9 q87 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                         have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q71) rfl
                                                         have q91 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q92 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q91 (Cash.L.negD _ _ _ q88 q86)
                                                         have q93 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)
                                                         have q94 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)
                                                         have q95 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)) 1 Cash.Proof.eps))
                                                         have q96 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                         have q98 := fun (q72 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q93 q19 (Cash.Proof.left0 _ _ _ _ _ q80 q94)
                                                           (Cash.Proof.left1 _ _ _ _ _ q20 q95) _ _ _ _ q72 q75 q92 q96 (@Eq.refl Bool true)
                                                         have q99 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q100 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                                         have q101 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q102 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)) 1 Cash.Proof.eps))
                                                         have q103 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q104 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q105 := Cash.Proof.both _ _ _ _ _ _ _ q103 q104 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q106 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                           (Cash.Proof.pre w 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)) 1 Cash.Proof.eps)))
                                                         have q108 := fun (q70 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)) 6) =>
                                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ q93 (Cash.L.linkNeg _ _ _ q100 q99) (Cash.Proof.left0 _ _ _ _ _ q99 q94) (Cash.Proof.left0 _ _ _ _ _ q101 q102) _ 6 _ 7 (Cash.L.refute _ _ q98)
                                                           (Cash.L.negD _ _ 5 q99 (Cash.L.packD _ _ q61)) q70 (Cash.L.negD _ _ _ q105 q106) (@Eq.refl Bool true)
                                                         have q109 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) (@Cash.Proof.normAtom ℝ q4
                                                           (lint K)) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ q4 (log q2)) q10) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                           (@Cash.Proof.aj ℝ _ _ _))) (And.right (Cash.L.Rules.exp (w + lint K)))
                                                         have q110 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q71))
                                                         have q111 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q112 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q71)
                                                         have q113 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q111 q94) q112
                                                         have q114 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q115 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                                           (Cash.Proof.leaf ⟨1, 0, 0⟩ q71))) 1 Cash.Proof.eps))
                                                         have q116 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q117 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                           ⟨1, 0, 0⟩ q71))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q119 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                           (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q71))) 1 Cash.Proof.eps)))
                                                         have q121 := fun (q69 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q110 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q7) q113 (Cash.Proof.left0 _ _ _ _ _ q114 q115) _ _ 4 7
                                                           (Cash.L.refute _ _ q108) q69 (Cash.L.packD _ _ q109) (Cash.L.negD _ _ _ q118 q119) (@Eq.refl Bool true)
                                                         have q123 := fun (q64 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q5) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q65
                                                           (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q67 (@Cash.Proof.azr ℝ q4 q7) 1 _ 6 _ (Cash.L.packD _ _ q8) q68 (@Cash.L.negD ℝ _ _ _ 5 q63 q64) (Cash.L.refute _ _ q121) rfl
                                                         have q124 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q16) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q63 (Cash.L.refute _ _ q123))
                                                         have q125 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                         have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q125 rfl
                                                         have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                                         have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q71) rfl
                                                         have q129 := Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@Cash.Proof.aj ℝ _ q7 _)
                                                         have q130 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.node q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q71))
                                                         have q131 := Cash.Proof.heqMul _ _ _ (@Cash.L.unpackD ℝ _ _ _ (Cash.L.packD _ _ q109)) (Cash.Proof.mulL _ _ _ _ _ _ q126 q129 q130)
                                                         have q132 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
                                                         have q133 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q132 rfl
                                                         have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q133
                                                         have q135 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                         have q136 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (lint K)) (Cash.Proof.normNeg _ _ _ q134 q135) (@Cash.Proof.ajs ℝ _ _ _)
                                                         have q137 := And.right (And.right (And.right (@lint_bound _ _ qi2)))
                                                         have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q136 q137
                                                         have q139 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have q140 := Cash.Proof.both _ _ _ _ _ _ _ q139 q81 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q141 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q34 rfl
                                                         have q142 := Cash.Proof.mulL _ _ _ _ _ _ q141 q84 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q143 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q142 (Cash.L.negD _ _ 5 q140 (Cash.L.packD _ _ q138))
                                                         have q144 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q145 := Cash.Proof.both _ _ _ _ _ _ _ q144 q87 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                         have q146 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q71)) Cash.Proof.Kind.ge
                                                           (Cash.L.negD _ _ _ q145 q143)
                                                         have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q34 rfl
                                                         have q148 := Cash.Proof.mulL _ _ _ _ _ _ q147 q90 (@Cash.Proof.aj ℝ _ _ _)
                                                         have q149 := Cash.Proof.hmul _ _ _ _ _ q146 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q148
                                                         have q150 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q131 q149 (@Cash.Proof.both ℝ _ _ _ _ _ _ q7 _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7
                                                           (@Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q4 q7)) (@Cash.Proof.aj ℝ _ _ q7))
                                                         have q151 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q124 q150 (@Cash.Proof.both ℝ _ _ q16 _ q7 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q16 q7) (@Cash.Proof.aj ℝ _ _ _))
                                                         have q152 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 138629436, 0⟩) (⟨0, 1, 0⟩) (⟨0, 138629437, 0⟩) rfl
                                                         have q153 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 138629437, 0⟩ Cash.Proof.eps)
                                                         have q154 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 138629437, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps))
                                                         have q155 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q152 q99 q153) q154
                                                         have q156 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q16 q7)
                                                         have q157 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 138629437, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)))
                                                           (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q16 q7))
                                                         have q158 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q62 q151 (Cash.Proof.both _ _ _ _ _ _ _ q155 q156 q157)
                                                         have q159 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨138629438, 0, 0⟩) (⟨0, 138629437, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q160 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                         have q161 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 200000000, 0⟩) (⟨200000000, 0, 0⟩) rfl
                                                         have q162 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q163 := Cash.Proof.right0 _ _ _ _ _ q162 (@Cash.Proof.aj ℝ q4 q5 q7)
                                                         have q164 := Cash.Proof.both _ _ _ _ _ _ _ q161 q163 (@Cash.Proof.azl ℝ q4 (Cash.Proof.node q5 q7))
                                                         have q165 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q5 q7)
                                                         have q166 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q159 q135 q160) q164 q165
                                                         have q169 := fun (q1 : ¬HR.rad K ≤ q2) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ q5 _ (@Cash.Proof.normAtom ℝ _ _)
                                                           (@Cash.Proof.normNeg ℝ _ q2 q16 q5 (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ q5)) (Cash.Proof.negLE _ _ _ q1) :);
                                                           have q39 := (Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q33)) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q35 q37 q38) :);
                                                           have q40 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q32 q39 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
                                                           (@Cash.Proof.aj ℝ _ _ _)) :); have q167 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q40 q158 q166 :);
                                                           have q168 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q167 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q66 (@Cash.Proof.both ℝ _ q16 _ q5 q7 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                           (@Eq.refl Bool true)) q111 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q168 :)
                                                         exact Classical.byContradiction q169))
    (digits K B) ne.map (dig_small K (fun z hz => (small z hz).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1 qi2 _ _ _ _
                                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                          let q4 := Cash.Proof.pre (log (rexp (w + lint K))) 1 Cash.Proof.eps
                                                                          let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                          let q6 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                                                                          have q7 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                                                                          have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                            (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w + lint K)))
                                                                          have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (w + lint K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (w + lint K))) q9
                                                                          have q11 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp
                                                                            (w + lint K)) 1 Cash.Proof.eps))
                                                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) q10 q11
                                                                          have q14 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) (@Cash.Proof.normAtom ℝ q3 (log (rexp w)))
                                                                          have q15 := @Cash.Proof.normAtom ℝ q3 (log (rexp (w + lint K)))
                                                                          have q16 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (w + lint K))) q15
                                                                          have q17 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                                                                          have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (w + lint K)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q19 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q20 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                                          have q21 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q22 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q27 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                                                          have q28 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                          have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q30 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                          have q31 := Cash.L.log2Upper _ _ q28 (Cash.Proof.left1 _ _ _ _ _ q29 q30)
                                                                          have q32 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                          have q33 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                          have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q33 rfl
                                                                          have q35 := Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have q36 := Cash.L.posScaleD _ _ _ 1 q27 q35 (Cash.L.packD _ _ q31)
                                                                          have q37 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                            (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q36
                                                                          have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨138629438, 0, 0⟩) (⟨138629438, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                          have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨138629438, 0, 0⟩) (⟨0, 200000000, 0⟩) q33 rfl
                                                                          have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have q41 := Cash.Proof.hmul _ _ _ _ _ q37 (@Cash.Proof.hpos ℝ q3 (⟨138629438, 0, 0⟩) rfl) q40
                                                                          have q42 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                                                          have q43 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                          have q44 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                          have q45 := Cash.L.log2Lower _ _ q28 (Cash.Proof.left0 _ _ _ _ _ q43 q44)
                                                                          have q46 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q47 := Cash.Proof.both _ _ _ _ _ _ _ q43 q46 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q48 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                          have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q33 rfl
                                                                          have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have q51 := Cash.L.posScaleD _ _ _ 2 q42 q50 (Cash.L.negD _ _ 1 q47 (Cash.L.packD _ _ q45))
                                                                          have q52 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q53 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                            (⟨50000000, 0, 34657358⟩) rfl
                                                                          have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q55 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                            (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q54 q51)
                                                                          have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨138629436, 0, 0⟩) (⟨0, 138629436, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                          have q57 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨138629436, 0, 0⟩) (⟨200000000, 0, 0⟩) q33 rfl
                                                                          have q58 := Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have q59 := Cash.Proof.hmul _ _ _ _ _ q55 (@Cash.Proof.hpos ℝ q3 (⟨138629436, 0, 0⟩) rfl) q58
                                                                          have q60 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp w))) q60
                                                                          have q62 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                          have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 w) q61 q62
                                                                          have q64 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q63 (And.right (Cash.L.Rules.exp w))
                                                                          have q65 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q66 := Cash.Proof.both _ _ _ _ _ _ _ q22 q65 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q67 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) Cash.Proof.Kind.eq
                                                                            (Cash.L.negD _ _ 4 q66 (Cash.L.packD _ _ q64))
                                                                          have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                          have q69 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                                                          have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                          have q71 := Cash.Proof.mulL _ _ _ _ _ _ q68 q70 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have q72 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q59 (Cash.Proof.heqMul _ _ _ q67 q71) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                            (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                          have q73 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨138629438, 0, 0⟩) (⟨0, 138629436, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have q74 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 200000000, 0⟩)
                                                                            (⟨200000000, 0, 0⟩) rfl
                                                                          have q75 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                          have q76 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                          have q77 := Cash.Proof.both _ _ _ _ _ _ _ q73 (Cash.Proof.right0 _ _ _ _ _ q74 q75) q76
                                                                          have q78 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                            (Cash.Proof.pre w 1 Cash.Proof.eps))
                                                                          have q79 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q41 q72 (Cash.Proof.right0 _ _ _ _ _ q77 q78)
                                                                          have q80 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ q3 w)
                                                                            (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ q5 _ q15 q21) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (Cash.L.Rules.exp
                                                                            (w + lint K)))
                                                                          have q81 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (lint K) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q82 := Cash.Proof.both _ _ _ _ _ _ _ q65 q81 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q83 := Cash.Proof.both _ _ _ _ _ _ _ q19 q82 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q84 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                            (Cash.Proof.pre (lint K) 1 Cash.Proof.eps)))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q83 (Cash.L.packD _ _ q80))
                                                                          have q85 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                          have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q85
                                                                          have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (lint K)) q86 (@Cash.Proof.ajs ℝ _ _ _)
                                                                          have q88 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q87 (And.left (@lint_bound _ _ qi2))
                                                                          have q89 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                          have q90 := Cash.Proof.both _ _ _ _ _ _ _ q89 q81 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                          have q92 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (lint K) 1 Cash.Proof.eps)
                                                                          have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q92 rfl
                                                                          have q94 := Cash.Proof.mulL _ _ _ _ _ _ q91 q93 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have q95 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q94 (Cash.L.negD _ _ 5 q90 (Cash.L.packD _ _ q88))
                                                                          have q96 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (lint K) 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                          have q97 := Cash.Proof.both _ _ _ _ _ _ _ q52 q96 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                          have q98 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre
                                                                            (lint K) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q97 q95)
                                                                          have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                          have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                                                                          have q101 := Cash.Proof.mulL _ _ _ _ _ _ q99 q100 (@Cash.Proof.aj ℝ _ _ _)
                                                                          have q102 := Cash.Proof.hmul _ _ _ _ _ q98 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q101
                                                                          have q103 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q84 q102 (@Cash.Proof.both ℝ _ q5 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q5 _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                            (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                          have q104 := Cash.Proof.right0 _ _ _ _ _ q85 (@Cash.Proof.azl ℝ q3 q5)
                                                                          have q105 := @Cash.Proof.aj ℝ q3 q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                                          have q106 := @Cash.Proof.azr ℝ q3 (Cash.Proof.node q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6))
                                                                          have q107 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q104 q105) q65 q106
                                                                          have q108 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q79 q103 q107
                                                                          have q110 := fun (q1 : ¬rexp w ≤ rexp (w + lint K)) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (fun
                                                                            (q2 : Cash.L.D (Cash.Proof.node q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q16 (Cash.Proof.left1 _ _ _ _ _ q18 q17)
                                                                            (Cash.Proof.left0 _ _ _ _ _ q19 q20) _ 1 1 6 q7 (Cash.L.packD _ _ q8) (Cash.L.packD _ _ q13) (Cash.L.negD _ _ _ q23 q2) (@Eq.refl Bool true) :);
                                                                            have q26 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q23
                                                                            (Cash.L.refute _ _ q25)) :); have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q108 (@Cash.Proof.both ℝ _ _ _ q5 _ _ _ _ q19 q60
                                                                            (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q109 :)
                                                                          exact Classical.byContradiction q110))))
    (lint K*g) (by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 _ _ _ _
                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                    let q4 := Cash.Proof.pre g 1 Cash.Proof.eps
                    let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                    let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)
                    have q7 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q8 := Cash.Proof.left0 _ _ _ _ _ q7 (@Cash.Proof.azl ℝ q3 q5)
                    have q9 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                    have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q11 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q13 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q14 := Cash.Proof.both _ _ _ _ _ _ _ q7 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q5 _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q10) (@Cash.Proof.ajs ℝ _ q5 _)) h
                    have q16 := Cash.L.negD _ _ 6 q12 (Cash.L.negD _ _ 5 q14 (Cash.L.packD _ _ q15))
                    have q18 := fun (q2 : Cash.L.D q6 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q8 (@Cash.Proof.azr ℝ q3 q6) _ 1 5 _
                      (@Cash.L.topD ℝ q3 q5) q9 q16 q2 rfl
                    have q19 := @Cash.L.unpackD ℝ q3 q6 Cash.Proof.Kind.ge (Cash.L.refute _ _ q18)
                    have q20 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                    have q21 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                    have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q23 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                    have q24 := Cash.L.log2Upper _ _ q21 (Cash.Proof.left1 _ _ _ _ _ q22 q23)
                    have q25 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                    have q26 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                    have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q26 rfl
                    have q28 := Cash.Proof.mulL _ _ _ _ _ _ q25 q27 (@Cash.Proof.aj ℝ _ _ _)
                    have q29 := Cash.L.posScaleD _ _ _ 1 q20 q28 (Cash.L.packD _ _ q24)
                    have q30 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q29
                    have q31 := @Cash.Proof.hpos ℝ q3 (⟨2402265100367121, 0, 49999999⟩) rfl
                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) q26 rfl
                    have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
                    have q35 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                    have q36 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                    have q37 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                    have q38 := Cash.L.log2Lower _ _ q21 (Cash.Proof.left0 _ _ _ _ _ q36 q37)
                    have q39 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q40 := Cash.Proof.both _ _ _ _ _ _ _ q36 q39 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q41 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                    have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q26 rfl
                    have q43 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ _ _ _)
                    have q44 := Cash.L.posScaleD _ _ _ 2 q35 q43 (Cash.L.negD _ _ 1 q40 (Cash.L.packD _ _ q38))
                    have q45 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                    have q46 := Cash.Proof.both _ _ _ _ _ _ _ q10 q45 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q47 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                      ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q46 q44)
                    have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                    have q49 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) q26 rfl
                    have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ _ _ _)
                    have q51 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q30 q31 q34) (Cash.Proof.hmul _ _ _ _ _ q47 q31 q50) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                      (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) q37)
                    let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (lint K) 1 q4)
                    let q54 := Cash.Proof.pre (Cash.L.Lg q53) 1 Cash.Proof.eps
                    have q55 := Cash.Proof.left0 _ _ _ _ _ q7 (@Cash.Proof.azl ℝ q3 q53)
                    have q57 := Cash.Proof.preL (lint K) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q4)
                    have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                    have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                    have q61 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q60 q9
                    have q62 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                    have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q62
                    have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (lint K)) q63 (@Cash.Proof.ajs ℝ _ _ _)
                    have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q64 (And.left (@lint_bound _ _ qi2))
                    have q66 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q67 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (lint K) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 q67 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                    have q70 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (lint K) 1 Cash.Proof.eps)
                    have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q70 rfl
                    have q72 := Cash.Proof.mulL _ _ _ _ _ _ q69 q71 (@Cash.Proof.aj ℝ _ _ _)
                    have q73 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q72 (Cash.L.negD _ _ 5 q68 (Cash.L.packD _ _ q65))
                    have q74 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (lint K) 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                    have q75 := Cash.Proof.both _ _ _ _ _ _ _ q10 q74 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                    have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                    have q78 := Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@Cash.Proof.aj ℝ _ _ _)
                    have q79 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q78 (Cash.L.negD _ _ _ q75 q73)
                    have q80 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (lint K) 1 Cash.Proof.eps))
                    have q81 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (lint K) 1 Cash.Proof.eps))
                    let q82 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (lint K) 1 Cash.Proof.eps))) 1 Cash.Proof.eps
                    let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                    have q84 := Cash.Proof.left0 _ _ _ _ _ q22 (@Cash.Proof.azl ℝ q3 q83)
                    have q85 := @Cash.Proof.cLeaf ℝ q3 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q86 := Cash.Proof.both _ _ _ _ _ _ _ q39 q85 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q87 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q82))
                    have q89 := fun (q59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (lint K) 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q80 q21 (Cash.Proof.left0 _ _ _ _ _ q66 q81) q84 _ _ _ 7 q59 q61 q79
                      (Cash.L.negD _ _ _ q86 q87) (@Eq.refl Bool true)
                    have q92 := fun (q90 : Cash.L.D q5 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q8 (@Cash.Proof.azr ℝ q3 q6) _ 1 5 _ q90 q9 q16
                      (@Cash.L.topD ℝ q3 q6) rfl
                    have q94 := fun (q56 : Cash.L.D q53 6) => Cash.L.Product.conflict _ _ _ q58 _ _ _ (Cash.L.refute _ _ q89) (Cash.L.refute _ _ q92) q56 rfl
                    have q95 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                    have q96 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (lint K) 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ g _ q5 q53 (@Cash.Proof.normAtom ℝ q3 (lint K)) (@Cash.Proof.normAtom ℝ _ g) q58) q96
                    have q98 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (lint K) 1 q4))
                    have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q97 q98
                    have q101 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (lint K) 1 q4) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q102 := Cash.Proof.both _ _ _ _ _ _ _ q10 q101 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q105 := @Cash.Proof.cLeaf ℝ q3 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                    let q109 := Cash.Proof.node (Cash.Proof.node q6 q106) q83
                    have q110 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q111 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                    have q112 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                    have q113 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q110 q111) q85 q112
                    have q114 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q80 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q53) q58 (@Cash.Proof.ajs ℝ q3 q83 q6) q113
                    have q115 := @Cash.L.weaken ℝ _ q53 1 3 rfl (Cash.L.refute _ _ q94)
                    have q116 := @Cash.Proof.cLeaf ℝ q3 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q117 := @Cash.Proof.cLeaf ℝ q3 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q118 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q119 := Cash.Proof.both _ _ _ _ _ _ _ q118 q117 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q120 := Cash.Proof.both _ _ _ _ _ _ _ q119 q116 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                    have q122 := fun (q108 : Cash.L.D q109 3) => Cash.L.orClash _ _ _ _ q114 q115 (Cash.L.negD _ _ _ q120 q108)
                    have q123 := @Cash.L.unpackD ℝ q3 q109 Cash.Proof.Kind.eq (Cash.L.refute _ _ q122)
                    have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q82) rfl
                    have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q54) rfl
                    have q126 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)
                    have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 (@Eq.refl Bool true)
                    have q128 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                    have q129 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q82)
                    have q130 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q127 q125 q128) q124 q129
                    have q134 := fun (q132 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q82)) 1) =>
                      Cash.L.OrderBox.conflict _ _ _ _ _ _ q80 q21 (Cash.Proof.left0 _ _ _ _ _ q66 q81) q84 _ _ _ 2 (@Cash.L.topD ℝ _ _) q61 q79 (@Cash.L.negD ℝ _ _ _ 1 q86 q132) rfl
                    have q135 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q83) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q86
                      (Cash.L.refute _ _ q134))
                    have q139 := fun (q1 : ¬1 ≤ lint K * g) => have q100 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q99 (Cash.Proof.negLE _ _ _ q1) :); have q104 := (fun (q52 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) 5) =>
                      Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q53) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q55 (@Cash.Proof.azr ℝ _ _) _ _ 2 _ (Cash.L.refute _ _ q94) q95 (Cash.L.negD _ _ 1 q102
                      (Cash.L.packD _ _ q100)) q52 rfl :); have q107 := (@Cash.L.unpackD ℝ q3 q106 Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q105 (Cash.L.refute _ _ q104)) :); have q131 := (Cash.Proof.hadd _ _ _ _ _ q107
                      (Cash.Proof.heqMul _ _ _ q123 q130) (@Cash.Proof.right0 ℝ _ _ _ q106 _ _ (@Cash.Proof.right1 ℝ _ _ _ q106 _ _ q117 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                      have q136 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q131 q135 (@Cash.Proof.right1 ℝ _ _ q83 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q83 _ _ q85 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                      have q137 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q51 q136 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q39 (@Cash.Proof.azl ℝ _ _)) :);
                      have q138 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q137 q118 :); (Cash.Proof.hfalse q138 :)
                    exact Classical.byContradiction q139))
  obtain ⟨y,tag,use,ey,cy⟩ := recode t u v
  refine ⟨y,tag,use,?_,?_⟩
  · rw [ey]
    rw [digits,Finset.card_map] at e
    apply mul_le_mul_of_nonneg_left (le_trans _ e) (by positivity)
    exact sub_le_sub le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2 _ _ _ _
                                 have q2 := @NumberField.to_charZero _ _ qi2
                                 let q3 : ℝ := Nat.cast (finrank ℚ K)
                                 let q4 := rexp (-(lint K * g))
                                 let q5 := rexp (-g)
                                 let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 let q8 := Cash.Proof.pre (lint K) 1 Cash.Proof.eps
                                 let q9 := Cash.Proof.pre g 1 q8
                                 let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                 let q11 := Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                 have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q8) rfl
                                 have q13 := Cash.Proof.preL g _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q8)
                                 have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                                 have q15 := Cash.Proof.mulL _ _ _ _ _ _ q12 q14 (@Cash.Proof.ajs ℝ _ _ _)
                                 have q16 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q17 := Cash.Proof.pre g 1 Cash.Proof.eps
                                 have q18 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q19 := Cash.Proof.both _ _ _ _ _ _ _ q16 q18 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q20 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q20
                                 let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                 have q23 := @Cash.Proof.ajs ℝ q7 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 g) q21 q23
                                 have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 h
                                 let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                 have q28 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                 have q29 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q30 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q27 q29 (@Cash.Proof.azl ℝ q7 q27)
                                 have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                 have q32 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                                 have q33 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q31 q32
                                 have q34 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 2) q34
                                 have q36 := @Cash.Proof.ajs ℝ q7 q27 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                 have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (lint K)) q35 q36
                                 have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 (And.left (@lint_bound _ _ qi2))
                                 have q39 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q40 := Cash.Proof.both _ _ _ _ _ _ _ q29 q39 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                 have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                 have q43 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ _ _ _)
                                 have q44 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q43 (Cash.L.negD _ _ 5 q40 (Cash.L.packD _ _ q38))
                                 have q45 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                 have q46 := Cash.Proof.both _ _ _ _ _ _ _ q20 q45 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                 have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                 have q49 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q27
                                 have q50 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49) (Cash.L.negD _ _ _ q46 q44)
                                 have q51 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q27) 1 Cash.Proof.eps)
                                 have q53 := Cash.Proof.left1 _ _ _ _ _ q51 (@Cash.Proof.azr ℝ q7 q52)
                                 have q54 := @Cash.L.topD ℝ q7 (Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                 have q56 := fun (q26 : Cash.L.D q27 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q27) q28 q30 q53 _ _ _ _ q26 q33 q50 q54 (@Eq.refl Bool true)
                                 have q58 := fun (q6 : Cash.L.D q11 2) => Cash.L.Product.conflict _ _ _ q15 6 _ 1 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q25)) (Cash.L.refute _ _ q56) (@Cash.L.negD ℝ _ q11 _ 2
                                   (@Cash.Proof.both ℝ _ q10 _ _ q27 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q6) rfl
                                 have q59 := @Cash.L.unpackD ℝ q7 q11 Cash.Proof.Kind.ge (Cash.L.refute _ _ q58)
                                 have q60 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                 have q61 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                 have q62 := Cash.L.log2Upper _ _ q28 (Cash.Proof.left1 _ _ _ _ _ q51 q61)
                                 have q63 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                 have q64 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                 have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q64 rfl
                                 have q66 := Cash.Proof.mulL _ _ _ _ _ _ q63 q65 (@Cash.Proof.aj ℝ _ _ _)
                                 have q67 := Cash.L.posScaleD _ _ _ 1 q60 q66 (Cash.L.packD _ _ q62)
                                 have q68 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q67
                                 have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨138629438, 0, 0⟩) (⟨138629438, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                 have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨138629438, 0, 0⟩) (⟨0, 200000000, 0⟩) q64 rfl
                                 have q71 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ _ _ _)
                                 have q72 := Cash.Proof.hmul _ _ _ _ _ q68 (@Cash.Proof.hpos ℝ q7 (⟨138629438, 0, 0⟩) rfl) q71
                                 let q74 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                 let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 q74)
                                 let q76 := Cash.Proof.pre (Cash.L.Lg q75) 1 Cash.Proof.eps
                                 let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                 let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                 let q79 := Cash.Proof.pre (Cash.L.Lg q78) 1 Cash.Proof.eps
                                 let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
                                 let q81 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps)
                                 let q82 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
                                 let q83 := Cash.Proof.node q77 (Cash.Proof.node q80 (Cash.Proof.leaf ⟨0, 1, 0⟩ q82))
                                 have q84 := Cash.Proof.preR (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q74)
                                 have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                 let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                 let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                                 have q88 := @Cash.Proof.cLeaf ℝ q7 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q89 := @Cash.Proof.cLeaf ℝ q7 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q91 := Cash.Proof.left1 _ _ _ _ _ q90 (@Cash.Proof.azr ℝ q7 q77)
                                 have q92 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q78) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q75) q85
                                   (@Cash.Proof.aj ℝ q7 q86 q87) q91
                                 let q94 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                 have q95 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q94)
                                 have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q95) (@Eq.refl Bool true)
                                 have q97 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                   (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-(lint K * g))))
                                 let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre q3 1 q94))
                                 let q101 := Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre q5 1 Cash.Proof.eps)
                                 let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                                 have q103 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q5 1 Cash.Proof.eps)
                                 have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q103) rfl
                                 have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast m)) q105 (@Cash.Proof.azr ℝ q7 q81)
                                 have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q106 (@Cash.Rules.natNonneg ℝ q7 m)
                                 have q108 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7)
                                   (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                 have q110 := fun (q100 : Cash.L.D q102 2) => Cash.L.Product.conflict _ _ _ q104 5 1 _ (Cash.L.packD _ _ q107) (Cash.L.packD _ _ q108) q100 (@Eq.refl Bool true)
                                 have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 (Nat.cast m)) q85
                                 have q112 := Cash.Proof.normMul _ _ _ _ _ q111 (@Cash.Proof.normAtom ℝ q7 q4) q96
                                 have q113 := @Cash.Proof.cLeaf ℝ q7 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q114 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q7 q5) q104
                                 have q115 := @Cash.Proof.aj ℝ q7 q99 (Cash.Proof.leaf ⟨0, 1, 0⟩ q101)
                                 have q116 := Cash.Proof.normSub _ _ _ _ _ q112 (Cash.Proof.normNeg _ _ _ q114 q113) q115
                                 have q118 := @Cash.Proof.cLeaf ℝ q7 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q119 := @Cash.Proof.left1 ℝ _ q99 (Cash.Proof.leaf ⟨0, 1, 0⟩ q101) q102 Cash.Proof.z q99 q118 (@Cash.Proof.azr ℝ q7 q99)
                                 let q120 := Cash.Proof.pre (Cash.L.Lg q102) 1 Cash.Proof.eps
                                 have q121 := @Cash.Proof.cLeaf ℝ q7 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q122 := Cash.Proof.pre (Cash.L.Lg q99) 1 Cash.Proof.eps
                                 let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                                 have q124 := Cash.Proof.left1 _ _ _ _ _ q121 (@Cash.Proof.azr ℝ q7 q123)
                                 let q125 := Cash.Proof.leaf ⟨0, 1, 0⟩ q120
                                 let q126 := Cash.Proof.node q123 q125
                                 have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q76) (@Eq.refl Bool true)
                                 have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q79) rfl
                                 have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q82) rfl
                                 have q137 := Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@Cash.Proof.aj ℝ _ _ _)
                                 let q138 := Cash.Proof.leaf ⟨0, 2, 0⟩ q76
                                 let q139 := Cash.Proof.leaf ⟨2, 0, 0⟩ q82
                                 have q140 := @Cash.Proof.aj ℝ q7 q138 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q79) q139)
                                 let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
                                 have q144 := Cash.Proof.left0 _ _ _ _ _ q16 (@Cash.Proof.azl ℝ q7 q78)
                                 have q146 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q147 := Cash.Proof.both _ _ _ _ _ _ _ q20 q146 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q148 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q149 := Cash.Proof.both _ _ _ _ _ _ _ q16 q148 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ q78 _ _ (@Cash.Proof.normAtom ℝ q7 q3) q21 (@Cash.Proof.ajs ℝ _ q78 _)) (@deg_one _ _ qi2)
                                 have q151 := Cash.L.negD _ _ 6 q147 (Cash.L.negD _ _ 5 q149 (Cash.L.packD _ _ q150))
                                 have q153 := fun (q145 : Cash.L.D q78 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q78) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q144
                                   (@Cash.Proof.azr ℝ q7 q86) _ 1 5 _ q145 q32 q151 (@Cash.L.topD ℝ q7 q86) rfl
                                 let q154 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q78
                                 have q155 := Cash.Proof.left1 _ _ _ _ _ q88 (@Cash.Proof.azr ℝ q7 q154)
                                 have q156 := @Cash.Proof.cLeaf ℝ q7 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q157 := Cash.Proof.both _ _ _ _ _ _ _ q147 q156 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q159 := fun (q142 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q143) q86) 1) => Cash.L.tangentWeak _ _ _ _
                                   (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q78) q144 q155 (Cash.L.refute _ _ q153) (Cash.L.negD _ _ _ q157 q142)
                                 have q160 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q154 q80) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q157 (Cash.L.refute _ _ q159))
                                 have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q79) rfl
                                 have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q74) rfl
                                 have q163 := Cash.Proof.mulL _ _ _ _ _ _ q47 q162 (@Cash.Proof.aj ℝ _ _ _)
                                 let q164 := Cash.Proof.leaf ⟨2, 0, 0⟩ q74
                                 have q165 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q164) (Cash.Proof.leaf ⟨0, 2, 0⟩ q79)
                                 have q166 := Cash.Proof.hmul _ _ _ _ _ q160 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q163 q161 q165)
                                 have q168 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨138629438, 0, 0⟩) (⟨0, 2, 0⟩) (⟨138629436, 0, 0⟩) rfl
                                 let q169 := Cash.Proof.node q138 q164
                                 have q170 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨138629436, 0, 0⟩ Cash.Proof.eps) q169
                                 let q171 := Cash.Proof.node (Cash.Proof.leaf ⟨138629436, 0, 0⟩ Cash.Proof.eps) q169
                                 have q172 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q168 q170) (@Cash.Proof.aj ℝ q7 q171 q139)
                                 have q173 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q171 q139) (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q175 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 g) q18
                                 let q176 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                 have q177 := @Cash.Proof.cLeaf ℝ q7 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q178 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q5)) q177
                                 have q179 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ q176)
                                 have q180 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q175 q178 q179) (And.right (Cash.L.Rules.exp (-g)))
                                 have q181 := @Cash.Proof.cLeaf ℝ q7 q176 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q182 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q183 := Cash.Proof.both _ _ _ _ _ _ _ q181 q182 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 let q184 := Cash.Proof.leaf ⟨1, 0, 0⟩ q176
                                 have q185 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q184 q22) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q183 (Cash.L.packD _ _ q180))
                                 have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q176) rfl
                                 have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q17) rfl
                                 have q188 := Cash.Proof.mulL _ _ _ _ _ _ q186 q187 (@Cash.Proof.aj ℝ _ _ _)
                                 let q190 := Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 2, 0⟩ q17)
                                 have q192 := Cash.Proof.left0 _ _ _ _ _ q16 (@Cash.Proof.azl ℝ q7 q22)
                                 have q194 := fun (q191 : Cash.L.D q22 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q22) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q192
                                   (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q191 q32 (@Cash.L.negD ℝ _ _ _ 6 (@Cash.Proof.both ℝ _ _ _ _ q22 _ _ _ q20 q182 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q25)))
                                   (@Cash.L.topD ℝ _ _) rfl
                                 have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
                                 have q196 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q17) rfl
                                 have q197 := Cash.Proof.mulL _ _ _ _ _ _ q195 q196 (@Cash.Proof.aj ℝ _ _ q22)
                                 have q198 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q199 := @Cash.Proof.cLeaf ℝ q7 q17 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q200 := Cash.Proof.both _ _ _ _ _ _ _ q198 q199 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q17) rfl
                                 have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q13 rfl
                                 have q204 := Cash.Proof.mulR _ _ _ _ _ _ q202 q203 (@Cash.Proof.ajs ℝ _ q22 _)
                                 have q206 := fun (q189 : Cash.L.D q190 2) => have q201 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q197 (Cash.L.negD _ _ _ q200 q189) :);
                                   (Cash.L.Product.conflict _ _ _ q204 _ _ _ (Cash.L.refute _ _ q194) q44 q201 (@Eq.refl Bool true) :)
                                 have q207 := @Cash.L.unpackD ℝ q7 q190 Cash.Proof.Kind.ge (Cash.L.refute _ _ q206)
                                 have q208 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q185 q188) q207 (@Cash.Proof.both ℝ _ _ _ q10 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q10) (@Cash.Proof.cLeaf ℝ _ q17 _ _ (@Eq.refl Bool true))
                                   (@Cash.Proof.azr ℝ _ _))
                                 let q210 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                 let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ q210
                                 let q212 := Cash.Proof.node (Cash.Proof.node q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q122)) q211
                                 have q213 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normAtom ℝ q7 (log q4))
                                 have q214 := @Cash.Proof.cLeaf ℝ q7 q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q215 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q216 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q123 q77 Cash.Proof.z q123 q215 (@Cash.Proof.azl ℝ q7 q123)
                                 have q217 := Cash.Proof.both _ _ _ _ _ _ _ q216 q214 (@Cash.Proof.azr ℝ q7 q123)
                                 have q218 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q75) q213 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q99) q96 (@Cash.Proof.aj ℝ q7 q77 q211) q217
                                 have q220 := @Cash.Proof.cLeaf ℝ q7 q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q221 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q222 := @Cash.Proof.cLeaf ℝ q7 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q223 := @Cash.Proof.both ℝ _ q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q122) (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q221 q222 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q224 := Cash.Proof.both _ _ _ _ _ _ _ q223 q220 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q210) (@Eq.refl Bool true)
                                 have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q76) rfl
                                 have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q122) rfl
                                 let q231 := Cash.Proof.leaf ⟨2, 0, 0⟩ q76
                                 let q232 := Cash.Proof.leaf ⟨0, 2, 0⟩ q122
                                 have q233 := Cash.Proof.mulL _ _ _ _ _ _ q229 q230 (@Cash.Proof.aj ℝ q7 q231 q232)
                                 let q234 := Cash.Proof.leaf ⟨2, 0, 0⟩ q210
                                 have q235 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q231 q232) q234
                                 have q238 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q239 := Cash.Proof.node q10 q164
                                 have q240 := Cash.Proof.both _ _ _ _ _ _ _ q238 (@Cash.Proof.ajs ℝ q7 q164 q10) (@Cash.Proof.azl ℝ q7 q239)
                                 have q241 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨138629436, 0, 0⟩ Cash.Proof.eps) q239
                                 let q242 := Cash.Proof.leaf ⟨2, 0, 0⟩ q176
                                 let q243 := Cash.Proof.node q232 q139
                                 have q244 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q139 q232) (@Cash.Proof.aj ℝ q7 q242 q243)
                                 let q245 := Cash.Proof.node (Cash.Proof.leaf ⟨138629436, 0, 0⟩ Cash.Proof.eps) q239
                                 let q246 := Cash.Proof.node q242 q243
                                 have q247 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q240 q241) q244 (@Cash.Proof.aj ℝ q7 q245 q246)
                                 have q248 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q234
                                 have q249 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q245 q246) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q234)
                                 have q251 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                 have q252 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have q253 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q254 := Cash.L.log2Lower _ _ q28 (Cash.Proof.left0 _ _ _ _ _ q252 q253)
                                 have q255 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q256 := Cash.Proof.both _ _ _ _ _ _ _ q252 q255 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q257 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                 have q258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q64 rfl
                                 have q259 := Cash.Proof.mulL _ _ _ _ _ _ q257 q258 (@Cash.Proof.aj ℝ _ _ _)
                                 have q260 := Cash.L.posScaleD _ _ _ 2 q251 q259 (Cash.L.negD _ _ 1 q256 (Cash.L.packD _ _ q254))
                                 have q261 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have q262 := Cash.Proof.both _ _ _ _ _ _ _ q20 q261 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q263 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q262 q260)
                                 have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨138629436, 0, 0⟩) (⟨0, 138629436, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                 have q265 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨138629436, 0, 0⟩) (⟨200000000, 0, 0⟩) q64 rfl
                                 have q266 := Cash.Proof.mulL _ _ _ _ _ _ q264 q265 (@Cash.Proof.aj ℝ _ _ _)
                                 have q267 := Cash.Proof.hmul _ _ _ _ _ q263 (@Cash.Proof.hpos ℝ q7 (⟨138629436, 0, 0⟩) rfl) q266
                                 have q268 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q74) rfl
                                 have q269 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 q3) q268
                                 have q270 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q271 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q272 := Cash.Proof.leaf ⟨0, 2, 0⟩ q74
                                 have q273 := @Cash.Proof.normNeg ℝ _ (2 * q3) q164 q272 q269 q270
                                 have q274 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (lint K)) q273 (@Cash.Proof.ajs ℝ q7 q27 q272)
                                 have q275 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q274 (And.left (And.right (@lint_bound _ _ qi2)))
                                 have q276 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q277 := Cash.Proof.both _ _ _ _ _ _ _ q276 q39 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q278 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q74) rfl
                                 have q279 := Cash.Proof.mulL _ _ _ _ _ _ q278 q42 (@Cash.Proof.aj ℝ _ q78 _)
                                 have q280 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q279 (Cash.L.negD _ _ 5 q277 (Cash.L.packD _ _ q275))
                                 have q281 := Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ q78 _ q143 _ _ _ _ q148 q45 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q280
                                 have q282 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q143 (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) Cash.Proof.Kind.ge q281
                                 have q283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q74) rfl
                                 have q284 := Cash.Proof.mulL _ _ _ _ _ _ q283 q48 (@Cash.Proof.aj ℝ q7 q272 q27)
                                 have q285 := Cash.Proof.hmul _ _ _ _ _ q282 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q284
                                 have q286 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q267 q285 (@Cash.Proof.both ℝ _ _ _ q272 q27 _ _ _ (@Cash.Proof.aj ℝ _ _ q272) (@Cash.Proof.aj ℝ _ _ q27) (@Cash.Proof.aj ℝ _ _ _))
                                 have q287 := Cash.Proof.preR g _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q8)
                                 have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
                                 have q289 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (lint K)) (@Cash.Proof.normAtom ℝ q7 g) q288
                                 have q290 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q289 q198) (@Cash.Proof.normNeg ℝ _ _ q211 _ (@Cash.Proof.normAtom ℝ q7 (log q4)) q220) (@Cash.Proof.aj ℝ _ _ _)
                                 have q291 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q290 (And.right (Cash.L.Rules.exp (-(lint K * g))))
                                 have q292 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q293 := Cash.Proof.both _ _ _ _ _ _ _ q292 q214 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q294 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q10 q211) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q293 (Cash.L.packD _ _ q291))
                                 have q295 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
                                 have q296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q210) rfl
                                 let q297 := Cash.Proof.leaf ⟨0, 2, 0⟩ q9
                                 let q298 := Cash.Proof.leaf ⟨0, 2, 0⟩ q210
                                 have q299 := Cash.Proof.mulL _ _ _ _ _ _ q295 q296 (@Cash.Proof.aj ℝ q7 q297 q298)
                                 have q310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q122) rfl
                                 have q311 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q120) (@Eq.refl Bool true)
                                 let q312 := Cash.Proof.leaf ⟨2, 0, 0⟩ q122
                                 have q313 := @Cash.Proof.aj ℝ q7 q312 (Cash.Proof.leaf ⟨0, 2, 0⟩ q120)
                                 let q316 := Cash.Proof.node (Cash.Proof.node q184 q87) q125
                                 have q318 := @Cash.Proof.cLeaf ℝ q7 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q319 := Cash.Proof.both _ _ _ _ _ _ _ q177 q318 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q320 := Cash.Proof.both _ _ _ _ _ _ _ q319 q121 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q324 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q120) rfl
                                 have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q176) rfl
                                 have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q82) rfl
                                 have q327 := Cash.Proof.mulL _ _ _ _ _ _ q325 q326 (@Cash.Proof.aj ℝ _ _ _)
                                 let q328 := Cash.Proof.leaf ⟨0, 2, 0⟩ q176
                                 let q329 := Cash.Proof.leaf ⟨0, 2, 0⟩ q82
                                 have q330 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q328 q329) (Cash.Proof.leaf ⟨2, 0, 0⟩ q120)
                                 let q334 := Cash.Proof.node q297 q272
                                 have q335 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 138629436, 0⟩ Cash.Proof.eps) q334
                                 have q336 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q272 q297) q335
                                 let q337 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 138629436, 0⟩ Cash.Proof.eps) q334
                                 let q338 := Cash.Proof.node q328 (Cash.Proof.node q312 q329)
                                 have q339 := Cash.Proof.right0 _ _ _ _ _ q336 (@Cash.Proof.aj ℝ q7 q337 q338)
                                 let q340 := Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q27
                                 have q341 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q337 q338) (Cash.Proof.node q340 q298)
                                 have q342 := Cash.Proof.both _ _ _ _ _ _ _ q339 (@Cash.Proof.aj ℝ q7 q340 q298) q341
                                 have q344 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨138629436, 0, 0⟩) (⟨0, 138629436, 0⟩) rfl
                                 have q345 := @Cash.Proof.aLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q346 := Cash.Proof.both _ _ _ _ _ _ _ q345 q270 (@Cash.Proof.azr ℝ _ _)
                                 let q347 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                 have q348 := Cash.Proof.both _ _ _ _ _ _ _ q344 q346 (@Cash.Proof.azl ℝ q7 q347)
                                 have q349 := @Cash.Proof.cLeaf ℝ q7 q176 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q350 := @Cash.Proof.cLeaf ℝ q7 q122 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q351 := @Cash.Proof.cLeaf ℝ q7 q82 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q352 := Cash.Proof.both _ _ _ _ _ _ _ q350 q351 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q353 := @Cash.Proof.both ℝ _ q242 q243 q328 (Cash.Proof.node q312 q329) Cash.Proof.z Cash.Proof.z Cash.Proof.z q349 q352 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                 have q354 := Cash.Proof.both _ _ _ _ _ _ _ q348 q353 (@Cash.Proof.azr ℝ q7 q347)
                                 have q355 := @Cash.Proof.cLeaf ℝ q7 q210 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q356 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 200000000, 0⟩) (⟨200000000, 0, 0⟩) rfl
                                 have q357 := Cash.Proof.right0 _ _ _ _ _ q356 (@Cash.Proof.azl ℝ q7 q27)
                                 have q358 := Cash.Proof.both _ _ _ _ _ _ _ q357 q355 (@Cash.Proof.azr ℝ q7 q27)
                                 have q359 := Cash.Proof.both _ _ _ _ _ _ _ q354 q358 (@Cash.Proof.aj ℝ q7 q347 q27)
                                 have q362 := fun (q1 : ¬q3 * Nat.cast m * q4 ≤ Nat.cast m * q5) => have q117 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q116 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q128 := (fun
                                   (q98 : Cash.L.D q99 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q99) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q102) q119 q124 _ _ 1 _ q98
                                   (Cash.L.refute _ _ q110) (Cash.L.packD _ _ q117) (@Cash.L.topD ℝ q7 q126) (@Eq.refl Bool true) :); have q130 := (fun (q93 : Cash.L.D q75 6) => Cash.L.Product.conflict _ _ _ q96 _ 1 _ q93
                                   (Cash.L.packD _ _ q97) (Cash.L.refute _ _ q128) rfl :); have q131 := (@Cash.L.weaken ℝ _ q75 1 3 rfl (Cash.L.refute _ _ q130) :); have q132 := (fun (q73 : Cash.L.D q83 3) =>
                                   Cash.L.orClash _ _ _ _ q92 q131 q73 :); have q133 := (@Cash.L.unpackD ℝ q7 q83 Cash.Proof.Kind.eq (Cash.L.refute _ _ q132) :); have q141 := (Cash.Proof.heqMul _ _ _ q133
                                   (Cash.Proof.mulL _ _ _ _ _ _ q134 q137 q140) :); have q167 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q141 q166 (@Cash.Proof.both ℝ _ q138 _ _ _ _ q139 _ (@Cash.Proof.right1 ℝ _ _ q164 q138 _ _
                                   (@Cash.Proof.aj ℝ _ q138 q164) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ q139 _ _ q139 (@Cash.Proof.cLeaf ℝ _ q79 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q139))
                                   (@Cash.Proof.aj ℝ _ _ q139)) :); have q174 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q72 q167 (Cash.Proof.left0 _ _ _ _ _ q172 q173) :); have q219 := (@Cash.L.weaken ℝ _ q99 1 3 rfl
                                   (Cash.L.refute _ _ q128) :); have q226 := (fun (q209 : Cash.L.D q212 3) => Cash.L.orClash _ _ _ _ q218 q219 (Cash.L.negD _ _ _ q224 q209) :); have q227 := (@Cash.L.unpackD ℝ q7 q212 Cash.Proof.Kind.eq
                                   (Cash.L.refute _ _ q226) :); have q236 := (Cash.Proof.heqMul _ _ _ q227 (Cash.Proof.mulL _ _ _ _ _ _ q233 q228 q235) :); have q237 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q208 q236
                                   (@Cash.Proof.right0 ℝ _ _ q234 _ _ _ (@Cash.Proof.both ℝ _ q10 _ q231 q232 _ _ _ (@Cash.Proof.ajs ℝ _ q10 q231) (@Cash.Proof.aj ℝ _ _ q232) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q234)) :);
                                   have q250 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q174 q237 (Cash.Proof.both _ _ _ _ _ _ _ q247 q248 q249) :); have q304 := (fun (q302 : Cash.L.D q81 6) =>
                                   Cash.L.Product.conflict _ _ _ q85 _ _ _ (Cash.L.refute _ _ q153) q302 (Cash.L.refute _ _ q130) rfl :); have q306 := (fun (q301 : Cash.L.D q102 6) => Cash.L.Product.conflict _ _ _ q104 _ 1 _
                                   (Cash.L.refute _ _ q304) (Cash.L.packD _ _ q108) q301 rfl :); have q308 := (fun (q300 : Cash.L.D q126 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q99)
                                   (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q102) q119 q124 _ _ 1 _ (@Cash.L.topD ℝ q7 q99) (Cash.L.refute _ _ q306) (Cash.L.packD _ _ q117) q300 rfl :);
                                   have q309 := (@Cash.L.unpackD ℝ q7 q126 Cash.Proof.Kind.gt (Cash.L.refute _ _ q308) :); have q314 := (Cash.Proof.hmul _ _ _ _ _ q309 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl)
                                   (Cash.Proof.mulL _ _ _ _ _ _ q310 q311 q313) :); have q317 := (@Cash.L.weaken ℝ _ q102 1 3 rfl (Cash.L.refute _ _ q306) :); have q322 := (fun (q315 : Cash.L.D q316 3) => Cash.L.orClash _ _ _ _
                                   (@Cash.L.prodLinked ℝ _ _ q81 _ q102 q87 q184 _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q81) (@Cash.L.linkGiven ℝ _ _ q5 _ q184 (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 (log q5)))
                                   (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q102) q104 (@Cash.Proof.ajs ℝ _ q87 q184) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q184 q87 _ _ _ q181 q89 (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
                                   (@Cash.Proof.azl ℝ _ _))) q317 (Cash.L.negD _ _ _ q320 q315) :); have q323 := (@Cash.L.unpackD ℝ q7 q316 Cash.Proof.Kind.eq (Cash.L.refute _ _ q322) :); have q331 := (Cash.Proof.heqMul _ _ _ q323
                                   (Cash.Proof.mulL _ _ _ _ _ _ q327 q324 q330) :); have q332 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q314 q331 (@Cash.Proof.both ℝ _ q312 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q328 q329 q312 _ _
                                   (@Cash.Proof.aj ℝ _ q312 q329) (@Cash.Proof.aj ℝ _ q328 _)) (@Cash.Proof.cLeaf ℝ _ q120 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q333 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                   (Cash.Proof.heqMul _ _ _ q294 q299) q332 (@Cash.Proof.left0 ℝ _ q297 q298 _ _ _ (@Cash.Proof.aj ℝ _ q297 _) (@Cash.Proof.aj ℝ _ _ q298)) :);
                                   have q343 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q286 q333 q342 :); have q360 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q250 q343 q359 :);
                                   have q361 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q360 (@Cash.Proof.both ℝ _ q10 _ q347 q27 _ _ _ q198 (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true))
                                   (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q361 :)
                                 exact Classical.byContradiction q362))
  · rw [mul_assoc]
    exact cy.trans (mul_le_mul_of_nonneg_left
      (c.trans (mul_le_mul_of_nonneg_left (absorb pc pd pos b.ell_pos (ell_one b r) _)
        (by (set_option backward.isDefEq.respectTransparency false in
             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
             have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)
             have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q3) rfl
             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q6 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps))
             have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q5 q6
             have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@Cash.Rules.natNonneg ℝ q2 m)
             have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
             have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps))
             have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Band.mu b)) q9 q10
             have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Band.mu_pos b)
             have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q2 (Band.mu b)) q4) q14
             have q16 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)))
             have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q15 q16
             have q20 := fun (q1 : ¬0 ≤ Nat.cast m * Band.mu b) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :);
               (Cash.L.Product.conflict _ _ _ q4 5 1 2 (Cash.L.packD _ _ q8) (Cash.L.packD _ _ q12) (Cash.L.negD _ _ 1 q13 (Cash.L.packD _ _ q18)) rfl :)
             exact Classical.byContradiction q20)))) (by positivity))

end Payload
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
