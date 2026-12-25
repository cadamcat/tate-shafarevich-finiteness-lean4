-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Primer
import OAI.NumberTheory.ShaAV.SF.Activation.Mount
import OAI.NumberTheory.ShaAV.SF.Activation.Endgame
import OAI.NumberTheory.ShaFiniteness.Activation.Rental

/- Modified from ShaFiniteness.Activation.Primed; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC ParamV OAI.NumberTheory.HeckeWeil.AR Jets

variable [TapeTheory] [FlagTheory.{1}]

namespace Activation.SceneV

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

private lemma transported_unwarp {x} {X : c.Flag} (h : c.S.Exposes c.slot x X)
    {b : d.script.Bop} (hb : ∀ σ, Eligible d.n c.l.safe (b σ)) :
    c.S.Transport c.slot (fun σ => unwarp (c.S.tape.act (b σ)) x) (unwarp (c.P.act b) X) :=
  h.unwarped (fun σ => (hb σ).rat) (fun σ => (hb σ).act _)
    (c.full.eligible_bijective hb)

set_option maxHeartbeats 4000000 in
private lemma sum_rare {f : d.script.Br → ℝ} {I : Finset d.script.Br}
    (hI : (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ I.card)
    (lo : ∀ σ ∈ I, f σ ≤ (Arch.fogV u + 1 / u.P ^ (8*A)) ^ 2)
    (hi : ∀ σ, f σ ≤ 16) :
    c.slot.val.width / d.script.g * ∑ σ, f σ ≤ scale c.q / u.L ^ (0.1:ℝ) := by
  classical
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q1 := ActDataV.script d
   let q2 := Script.g q1
   let q3 := scale c.q
   have q4 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (Square.Stamp.width (slot c).val / q2 * _a) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))) (@Eq.symm ℝ _ _ (@Finset.sum_add_sum_compl _ ℝ _ _ _ I f))
   have q5 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
   have q6 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q9 := Script.Br._proof_1 q1
   have q10 := @NumberField.to_finiteDimensional _ _ (@ActDataV.nf u d)
   have q11 := @Finset.sum_le_sum _ _ _ _ _ _ _ q6 (fun (q7 : Script.Br q1) (q8 : q7 ∈ Iᶜ) => hi q7)
   have q12 := @add_le_add _ _ _ q6 (@covariant_swap_add_of_covariant_add _ _ _ q6) _ _ _ _ (@Finset.sum_le_sum _ ℝ _ _ f _ I q6 lo) q11
   have q13 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ Real.instIsStrictOrderedRing
   have q14 := @PosMulReflectLE.toPosMulReflectLT _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ q13)
   have q15 := @div_nonneg _ _ _ q14 _ _ (LT.lt.le (Square.Stamp.width_pos ((slot c).val))) (LT.lt.le (Script.g_pos q1))
   have q16 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q5 q12 q15
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   let q18 := 1 / ParamV.P u ^ (8 * A)
   have q19 := @Finset.sum_const (Script.Br q1) ℝ I Real.instAddCommMonoid ((Arch.fogV u + q18) ^ 2 :)
   have q20 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (Square.Stamp.width (slot c).val / q2 * (_a + ∑ i ∈ Iᶜ, 16)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))) q19
   have q21 := @Finset.sum_const (Script.Br q1) ℝ Iᶜ Real.instAddCommMonoid 16
   have q22 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (Square.Stamp.width (slot c).val / q2 * (Finset.card I • (Arch.fogV u + q18) ^ 2 + _a)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) :) q21
   have q23 := @nsmul_eq_mul ℝ Real.semiring.toNonAssocSemiring (Finset.card I) ((Arch.fogV u + q18) ^ 2 :)
   have q24 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (Square.Stamp.width (slot c).val / q2 * (_a + Finset.card Iᶜ • 16)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))) q23
   have q25 := @nsmul_eq_mul ℝ Real.semiring.toNonAssocSemiring (Finset.card Iᶜ) 16
   have q26 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (Square.Stamp.width (slot c).val / q2 * (Nat.cast (Finset.card I) * (Arch.fogV u + q18) ^ 2 + _a)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) :) q25
   have q27 := @IsOrderedRing.toMulPosMono _ _ _ Real.instIsOrderedRing
   have q28 := @Nat.cast_nonneg' _ _ _ q6 Real.instZeroLEOneClass (Finset.card Iᶜ)
   have q29 := @le_add_of_nonneg_right _ _ _ q6 (Nat.cast (Finset.card I)) _ q28
   have q30 := @Nat.cast_add ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne (Finset.card I) (Finset.card Iᶜ)
   have q31 := @congrArg _ Prop _ _ (fun _a => _a = q2) (Eq.symm q30)
   have q32 := @Finset.card_add_card_compl (Script.Br q1) (fun a b => Classical.propDecidable (a = b)) (AlgEquiv.fintype ℚ q1.K) I
   have q33 := @congrArg _ Prop _ _ (fun _a => Nat.cast _a = q2) q32
   have q34 := @congrArg _ Prop _ _ (fun _a => _a = q2) (Script.card_br q1)
   have q35 := Eq.mpr (id q31) (Eq.mpr (id q33) (Eq.mpr (id q34) rfl))
   have q36 := @Eq.rec _ _ (fun x h => Nat.cast (Finset.card I) ≤ x) q29 _ q35
   have q37 := @AddGroup.existsAddOfLE ℝ Real.instAddGroup instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE
   have q38 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q27 q36 (@sq_nonneg _ _ _ q37 q5 q6 (Arch.fogV u + q18))
   have q40 := (by linarith : ((1 * 1 - 1 * (1 / X u)) * (1 * q2) - 1 * Nat.cast (Finset.card I) + (Nat.cast (Finset.card I) + Nat.cast (Finset.card Iᶜ) - q2) + (1 * (1 / X u) * (1 * q2) - 1 * Nat.cast (Finset.card Iᶜ)) = 0))
   have q41 := Mathlib.Tactic.CancelDenoms.sub_subst (@rfl ℝ (1 * 1)) (@rfl ℝ (1 * (1 / X u)))
   have q42 := Mathlib.Tactic.CancelDenoms.mul_subst q41 (@rfl ℝ (1 * q2)) (by norm_num : (@Eq ℝ (1 * 1) 1))
   have q43 := Mathlib.Tactic.CancelDenoms.sub_subst q42 (@rfl ℝ (1 * Nat.cast (Finset.card I)))
   have q44 := @congrArg _ Prop _ _ (fun _a => _a ≤ 0) (Mathlib.Tactic.Linarith.without_one_mul q43)
   have q45 := @Nat.card_eq_fintype_card (Script.Br q1) (AlgEquiv.fintype ℚ q1.K)
   have q46 := @congrArg _ Prop _ _ (fun _a => (1 - 1 / X u) * Nat.cast _a ≤ Nat.cast (Finset.card I)) q45
   have q47 := @congrArg _ Prop _ _ (fun _a => (1 - 1 / X u) * _a ≤ Nat.cast (Finset.card I)) (Script.card_br q1)
   have q48 := @Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ Real.instIsOrderedRing _ _ (Eq.mp q47 (Eq.mp q46 hI))
   have q49 := Mathlib.Tactic.Linarith.le_of_le_of_eq (Eq.mp q44 q48) (@sub_eq_zero_of_eq ℝ _ _ q2 q35)
   have q50 := Mathlib.Tactic.CancelDenoms.mul_subst (@rfl ℝ (1 * (1 / X u))) (@rfl ℝ (1 * q2)) (by norm_num : (@Eq ℝ (1 * 1) 1))
   have q51 := Mathlib.Tactic.CancelDenoms.sub_subst q50 (@rfl ℝ (1 * Nat.cast (Finset.card Iᶜ)))
   have q52 := @congrArg _ Prop _ _ (fun _a => _a < 0) (Mathlib.Tactic.Linarith.without_one_mul q51)
   have q56 := fun (q39 : 1 / X u * q2 < Nat.cast (Finset.card Iᶜ)) => have q53 := (Eq.mp q52 (@Mathlib.Tactic.Linarith.sub_neg_of_lt ℝ _ _ Real.instIsOrderedRing _ _ q39) :);
     have q54 := (@Mathlib.Tactic.Linarith.add_lt_of_le_of_neg _ _ _ Real.instIsStrictOrderedRing _ _ _ q49 q53 :); have q55 := (Eq.mp (@congrArg _ Prop _ _ (fun _a => _a < 0) q40) q54 :); (Mathlib.Tactic.Linarith.lt_irrefl q55 :)
   have q57 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q27 (le_of_not_gt q56) (by positivity : (@LE.le ℝ _ 0 16))
   have q58 := @add_le_add _ _ _ q6 (@covariant_swap_add_of_covariant_add _ _ _ q6) _ _ _ _ q38 q57
   have q59 := @div_nonneg _ _ _ q14 _ _ (LT.lt.le (Square.Stamp.width_pos (actSlot c.q))) (LT.lt.le (Script.g_pos q1))
   have q60 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q5 q58 q59
   have q61 := @mul_comm ℝ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring.toCommMagma (1 / X u) q2
   have q62 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (Square.Stamp.width (actSlot c.q) / q2 * (q2 * (Arch.fogV u + q18) ^ 2 + _a * 16)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) :) q61
   have q63 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (Square.Stamp.width (actSlot c.q) / q2 * (q2 * (Arch.fogV u + q18) ^ 2 + _a)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) :) (@mul_assoc ℝ Real.instSemigroup q2
     (1 / X u) 16)
   have q64 := @Distrib.leftDistribClass ℝ instDistribOfSemiring
   have q65 := @mul_add _ _ _ q64 q2 ((Arch.fogV u + q18) ^ 2 :) (1 / X u * 16)
   have q66 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (Square.Stamp.width (actSlot c.q) / q2 * _a) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))) (Eq.symm q65)
   have q67 := @mul_assoc ℝ Real.instSemigroup (Square.Stamp.width (actSlot c.q) / q2) q2 ((Arch.fogV u + q18) ^ 2 + 1 / X u * 16 :)
   have q68 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ _a (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))) (Eq.symm q67)
   have q69 := div_mul_cancel₀ (Square.Stamp.width (actSlot c.q)) (LT.lt.ne' (Script.g_pos q1))
   have q70 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (_a * ((Arch.fogV u + q18) ^ 2 + 1 / X u * 16)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) :) q69
   have q71 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (_a * ((Arch.fogV u + q18) ^ 2 + 1 / X u * 16)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)) :) (actSlot_width c.q)
   let q73 : ℝ := Nat.cast (Param.r u.base)
   let q74 := Real.log q73
   let q75 := HeckeWeil.Money.NormLemma.qp 99 0 * q74
   let q76 := q75 ^ HeckeWeil.Money.NormLemma.qp 0 9
   let q77 := q76⁻¹
   let q78 := Real.log (q77 * q3)
   let q79 := HeckeWeil.Money.scale 17745920 q78
   let q80 := Real.log q3
   let q81 := HeckeWeil.Money.scale 17745920 q80
   let q82 := ParamV.P u ^ 16000
   let q83 := q82⁻¹
   let q84 := q77 + q83
   let q85 := q84 ^ 2
   let q86 := Real.log q85
   let q87 := q79 + (q81 + HeckeWeil.Money.scale 17745920 q86)
   let q88 := Real.log q76
   let q89 := HeckeWeil.Money.scale 17745920 q88
   let q90 := Real.log q77
   have q91 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payLeaf 17745920 17745920 q90)
   have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q91
   let q93 := Real.log q74
   let q94 := Real.log q75
   let q95 := HeckeWeil.Money.scale 1774592 q94
   let q96 := HeckeWeil.Money.scale 1774592 q93 + q95
   let q97 := HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033471162 (Real.log 1) + q96
   let q98 := HeckeWeil.Money.scale 17745920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q97
   have q99 := HeckeWeil.Money.payRight _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q92)
   let q100 := Real.log q84
   let q101 := HeckeWeil.Money.scale 35491840 q100
   let q102 := q73⁻¹
   let q103 := HeckeWeil.Money.NormLemma.qp 15 0 * q102
   let q104 := q85 + q103
   let q105 := q104 * q3
   let q106 := Real.log q105
   let q107 := HeckeWeil.Money.scale 17745920 q106
   let q108 := Real.log q104
   let q109 := HeckeWeil.Money.scale 17745920 q108
   let q110 := q107 + q109
   let q111 := Real.log (HeckeWeil.Money.NormLemma.qp 0 9 * q105)
   let q112 := HeckeWeil.Money.scale 17745920 q111
   let q113 := q112 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q114 : ℝ := Nat.cast u.base.t
   let q115 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q114
   let q116 := Real.log q115
   let q117 := HeckeWeil.Money.scale 1774592 q116
   let q118 := Real.log q114
   let q119 := HeckeWeil.Money.scale 1774592 q118 + HeckeWeil.Money.scale 1774592 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q120 := q117 + q119 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q121 := q101 + q110 + q113 + q120
   let q122 := HeckeWeil.Money.scale 17745920 q90
   have q123 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeaf 0 17745920 q88)
   have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q123
   have q125 := HeckeWeil.Money.payRight _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q124)
   have q126 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q125)
   have q127 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q99) q126 (@HeckeWeil.Money.weakenEq q90 _ (@Real.log_inv q76))
   let q128 := HeckeWeil.Money.scale 0 q88 + q122
   let q129 := HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q128
   have q130 := HeckeWeil.Money.payRight _ _ _ q129 _ (@HeckeWeil.Money.payRight 17745920 _ _ q79 q86 (@HeckeWeil.Money.payRight 17745920 _ _ q81 q86 (@HeckeWeil.Money.payLeaf 0 17745920 q86)))
   have q131 := HeckeWeil.Money.payLeft _ _ _ q121 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q130)
   have q132 := HeckeWeil.Money.payLeft _ _ _ q120 _ (@HeckeWeil.Money.payLeft 35491840 _ _ q113 q100 (@HeckeWeil.Money.payLeft 35491840 q101 _ q110 q100 (@HeckeWeil.Money.payLeaf 35491840 35491840 q100)))
   let q133 := HeckeWeil.Money.scale 0 q86
   let q134 := q81 + q133
   let q135 := q79 + q134
   let q136 := q129 + q135
   let q137 := q98 + q136
   let q138 := HeckeWeil.Money.scale 70983680 q100
   let q139 := q138 + q110
   let q140 := q139 + q113
   let q141 := q140 + q120
   let q142 := q137 + q141
   have q143 := HeckeWeil.Money.payScale 17745920 2 (q137 + q121) q142 q100 (HeckeWeil.Money.payRight _ _ _ q137 _ q132)
   have q144 := HeckeWeil.Money.payLe _ _ _ _ _ _ q131 q143 (@HeckeWeil.Money.weakenEq q86 _ (@HeckeWeil.Money.DB.powLog q84 2))
   have q145 := HeckeWeil.Money.payLeaf 0 17745920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q145
   have q147 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q146)
   let q148 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q97
   let q149 := q148 + q136
   let q150 := q149 + q141
   have q151 := HeckeWeil.Money.payScale 1774592 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q150 q142 1 (HeckeWeil.Money.payLeft _ _ _ q141 _ q147)
   have q152 := HeckeWeil.Money.payLeaf 1774592 1774592 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q153 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q152
   have q154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q153
   have q155 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q154)
   have q156 := HeckeWeil.Money.payScale 1774592 1 q150 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 3549184
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q97 + q136 + q141) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (HeckeWeil.Money.payLeft _ _ _ q141 _ q155)
   have q157 := HeckeWeil.Money.payLe _ _ _ _ _ _ q151 q156 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q158 := HeckeWeil.Money.stepLL _ _ _ q127 (HeckeWeil.Money.stepLL _ _ _ q144 q157)
   have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 1774592 q119 _ q117 _ (@HeckeWeil.Money.payRight 1774592 _ _ _ _ (@HeckeWeil.Money.payLeaf 1774592 1774592 _)))
   have q160 := HeckeWeil.Money.payRight _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q159)
   have q161 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q141 _ q155) q160 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q162 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019274426 14196736 (Real.log 1)
   have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q162)
   let q164 := q117 + (HeckeWeil.Money.scale 1774592 q118 + HeckeWeil.Money.scale 3549184 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q165 := q164 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q166 := HeckeWeil.Money.payLeft _ _ _ (q140 + q165) _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q163)
   have q167 := HeckeWeil.Money.payLe _ _ _ _ _ _ q166 (@HeckeWeil.Money.payZero 14196736 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
   have q168 := HeckeWeil.Money.payLeaf 0 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
   have q169 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q168
   have q170 := HeckeWeil.Money.payRight _ _ _ q139 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q169)
   have q171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019274426 (Real.log 1) + q96) + q136) _
     (HeckeWeil.Money.payLeft _ _ _ q165 _ q170)
   have q172 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019274426 17745920 (Real.log 1)
   have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q172)
   let q174 := q112 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q175 := q139 + q174
   have q176 := HeckeWeil.Money.payLeft _ _ _ (q175 + q165) _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q173)
   have q177 := HeckeWeil.Money.payLeaf 0 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
   have q178 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q177
   have q179 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q178)
   let q180 := HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037020346 (Real.log 1) + q96
   have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q180 + q136) _ q179
   have q182 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q176 (HeckeWeil.Money.payNeg _ _ _ _ q181)
   have q183 := HeckeWeil.Money.payLe _ _ _ _ _ _ q171 q182 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 9))
   have q184 := HeckeWeil.Money.stepLL _ _ _ q161 (HeckeWeil.Money.stepLL _ _ _ q167 q183)
   have q185 := HeckeWeil.Money.payLeaf 3549184 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q185
   have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q186
   have q188 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q187)
   let q189 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052991674
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q180
   let q190 := q189 + q136
   let q191 := q175 + (q164 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q192 := HeckeWeil.Money.payScale 17745920 1 (q190 + (q175 + (q164 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 3549184 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q190 + q191) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q190 _ q188)
   have q193 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052991674 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q193
   have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q194
   have q196 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q195)
   have q197 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q192 (HeckeWeil.Money.payLeft _ _ _ q191 _ q196)
   have q198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q177
   have q199 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q198)
   have q200 := HeckeWeil.Money.payLe _ _ _ _ _ _ q197 (HeckeWeil.Money.payRight _ _ _ q190 _ q199) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl))
   have q201 := HeckeWeil.Money.payLeaf 0 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q201
   have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q202
   have q204 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q203)
   let q205 := q175 + (q164 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q206 := HeckeWeil.Money.payScale 1774592 2 (q190 + q205) (q190 + (q175 + (q164 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 3549184 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q190 _ q204)
   have q207 := HeckeWeil.Money.payLeaf 0 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q207
   have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q208
   have q210 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q209)
   have q211 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q206 (HeckeWeil.Money.payRight _ _ _ q190 _ q210)
   have q212 := HeckeWeil.Money.payRight _ _ _ q189 _ (@HeckeWeil.Money.payLeft 1774592 q129 _ q135 _ (@HeckeWeil.Money.payLeft 1774592 _ _ q128 _ (@HeckeWeil.Money.payLeaf 1774592 1774592 _)))
   have q213 := HeckeWeil.Money.payLe _ _ _ _ _ _ q211 (HeckeWeil.Money.payLeft _ _ _ q205 _ q212) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl))
   let q214 := HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035245754 (Real.log 1) + q96
   have q215 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049442490 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q215
   have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q216
   let q218 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q128
   let q219 := q218 + q135
   have q220 := HeckeWeil.Money.payLeft _ _ _ q219 _ (HeckeWeil.Money.payLeft _ _ _ q214 _ q217)
   let q221 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049442490
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q214
   let q222 := q221 + q219
   have q223 := HeckeWeil.Money.payScale 1774592 2 (q222 + q205) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052991674
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q214 + q219 + q205) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q205 _ q220)
   have q224 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035245754 1774592 (Real.log 1)
   have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052991674
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q224)
   have q226 := HeckeWeil.Money.payLeft _ _ _ q205 _ (HeckeWeil.Money.payLeft _ _ _ q219 _ q225)
   have q227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q207
   have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q227
   have q229 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q228)
   have q230 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q223 q226) (HeckeWeil.Money.payRight _ _ _ q222 _ q229) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q231 := HeckeWeil.Money.stepLL _ _ _ q200 (HeckeWeil.Money.stepLL _ _ _ q213 q230)
   have q232 := HeckeWeil.Money.payLeft _ _ _ q174 _ (@HeckeWeil.Money.payRight 17745920 _ q110 q138 q106 (@HeckeWeil.Money.payLeft 17745920 _ q107 q109 q106 (@HeckeWeil.Money.payLeaf 0 17745920 q106)))
   let q233 := q164 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q234 := HeckeWeil.Money.payRight _ _ _ q222 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q232)
   let q235 := HeckeWeil.Money.scale 0 q106
   have q236 := HeckeWeil.Money.payRight _ _ _ q235 _ (HeckeWeil.Money.payLeaf 17745920 17745920 q108)
   have q237 := HeckeWeil.Money.payLeft _ _ _ q174 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q236)
   have q238 := HeckeWeil.Money.payRight _ _ _ q222 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q237)
   have q239 := HeckeWeil.Money.payRight _ _ _ q218 _ (@HeckeWeil.Money.payRight 17745920 q134 _ q79 q80 (@HeckeWeil.Money.payLeft 17745920 q81 _ q133 q80 (@HeckeWeil.Money.payLeaf 17745920 17745920 q80)))
   let q240 := HeckeWeil.Money.scale 35491840 q108
   let q241 := q138 + (q235 + q240)
   have q242 := HeckeWeil.Money.payLeft _ _ _ (q241 + q174 + q233) _ (HeckeWeil.Money.payRight _ _ _ q221 _ q239)
   have q243 := HeckeWeil.Money.DB.rpPos _ q114 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q244 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q114 q114
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q114)))
   have q245 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q73) q244
   have q246 := HeckeWeil.Money.Translate.yes _ _ q245 (Param.r_eq u.base)
   have q247 := HeckeWeil.Money.stepTL _ _ _ q243 (HeckeWeil.Money.flipEq _ _ q246)
   have q248 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q73) q247
   have q249 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 15 0 q102) q248
   have q250 := HeckeWeil.Money.DB.addNP _ _ (HeckeWeil.Money.DB.evenNN q84 1) q249
   have q251 := HeckeWeil.Money.DB.mulPP _ _ q250 (scale_pos c.q)
   have q252 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q251)
   have q253 := HeckeWeil.Money.payLe _ _ _ _ _ _ q234 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q238 q242) q252
   have q254 := HeckeWeil.Money.payLeft _ _ _ q233 _ (@HeckeWeil.Money.payRight 17745920 _ q174 q241 q111 (@HeckeWeil.Money.payLeft 17745920 _ q112 _ q111 (@HeckeWeil.Money.payLeaf 0 17745920 q111)))
   let q255 := q79 + (HeckeWeil.Money.scale 35491840 q80 + q133)
   let q256 := q218 + q255
   let q257 := q221 + q256
   let q258 := HeckeWeil.Money.scale 0 q111
   have q259 := HeckeWeil.Money.payRight _ _ _ q241 _ (HeckeWeil.Money.payRight _ _ _ q258 _ q169)
   have q260 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q259)
   let q261 := q258 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q262 := HeckeWeil.Money.payLeft _ _ _ q261 _ (@HeckeWeil.Money.payRight 17745920 _ _ q138 q106 (@HeckeWeil.Money.payLeft 17745920 q235 q107 q240 q106 (@HeckeWeil.Money.payLeaf 0 17745920 q106)))
   have q263 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q262)
   have q264 := HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q105 _ (@HeckeWeil.Money.DB.scaleSame 0 9 q105) q251)
   have q265 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q257 _ q254) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q260 q263) (HeckeWeil.Money.weakenEq _ _ q264)
   let q266 := q138 + (q107 + q240)
   have q267 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015725242 1774592 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q267
   have q269 := HeckeWeil.Money.payRight _ _ _ q266 _ (HeckeWeil.Money.payRight _ _ _ q258 _ q268)
   let q270 := HeckeWeil.Money.scale 0 q118
   let q271 := q270 + HeckeWeil.Money.scale 3549184 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q272 := HeckeWeil.Money.payLeft _ _ _ (q117 + q271 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q269
   have q273 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 1774592 q271 _ q117 q118 (@HeckeWeil.Money.payLeft 1774592 q270 _ _ q118 (@HeckeWeil.Money.payLeaf 0 1774592 q118)))
   have q274 := HeckeWeil.Money.payRight _ _ _ (q266 + q261) _ q273
   have q275 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q257 _ q272) (HeckeWeil.Money.payRight _ _ _ q257 _ q274)
   let q276 := q266 + (q258 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015725242
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q277 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 1774592 q117 _ q271 q116 (@HeckeWeil.Money.payLeaf 1774592 1774592 q116))
   have q278 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q276 _ q277)
   have q287 := fun (q279 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q280 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q282 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q279 :); have q283 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q280 :); have q286 := (fun (q281 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q284 := (HeckeWeil.Money.stepTL _ _ _ q283 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q281) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q282 q284) :) :);
     (HeckeWeil.Money.refuteLe _ _ q286 :)
   have q288 := HeckeWeil.Money.protectCut _ q287 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q289 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q290 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q291 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q290
   have q292 := HeckeWeil.Money.NormLemma.tr _ _ _ q291 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q293 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q292
   have q294 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q293) (HeckeWeil.Money.NormLemma.rr q114)
   have q295 := HeckeWeil.Money.Translate.yes _ _ q294 (Param.t_big u.base)
   have q296 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q295
   have q297 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q288 q296)
   have q298 := HeckeWeil.Money.payLe _ _ _ _ _ _ q275 q278 (HeckeWeil.Money.flipEq _ _ q297)
   have q299 := HeckeWeil.Money.stepLL _ _ _ q253 (HeckeWeil.Money.stepLL _ _ _ q265 q298)
   have q300 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q158 q184) (HeckeWeil.Money.stepLL _ _ _ q231 q299)
   have q301 := HeckeWeil.Money.payLeaf 1774592 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q302 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q301)
   let q303 := HeckeWeil.Money.scale 0 q93 + q95
   let q304 := HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035245754 (Real.log 1) + q303
   let q305 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049442490
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q304
   let q306 := HeckeWeil.Money.scale 3549184 q116
   let q307 := q306 + q271
   let q308 := q276 + (q307 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q309 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q305 _ q302)
   have q310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035245754 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1774592 _ _ q95 q93
     (@HeckeWeil.Money.payLeaf 0 1774592 q93))
   have q311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049442490
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q310
   have q312 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q256 _ q311)
   have q313 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q93) _ (HeckeWeil.Money.payLeaf 1774592 1774592 q94)
   have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035245754 (Real.log 1)) _ q313
   have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049442490
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q314
   let q316 := q129 + q255
   have q317 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q316 _ q315)
   let q319 := HeckeWeil.Money.scale 1 q75
   let q320 := HeckeWeil.Money.scale 100 q74
   let q322 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q114)
   let q326 := HeckeWeil.Money.scale 0 q74
   let q327 := HeckeWeil.Money.scale 100 q115 + HeckeWeil.Money.scale 100 q322
   let q328 := q326 + q319 + q327
   have q329 := HeckeWeil.Money.payScale 1 100 q328 (q320 + q319 + q327) q74 (@HeckeWeil.Money.payLeft 100 _ _ _ q74 (@HeckeWeil.Money.payLeft 100 _ q320 q319 q74 (@HeckeWeil.Money.payLeaf 0 100 q74)))
   have q330 := HeckeWeil.Money.payScale 1 1 q328 (q326 + HeckeWeil.Money.scale 2 q75 + q327) q75 (@HeckeWeil.Money.payLeft 1 _ _ q327 q75 (@HeckeWeil.Money.payRight 1 q319 _ q326 q75 (@HeckeWeil.Money.payLeaf 1 1 q75)))
   have q332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q322) _ (HeckeWeil.Money.payLeaf 0 100 q115)
   have q333 := HeckeWeil.Money.payRight _ _ _ (q326 + HeckeWeil.Money.scale 2 q75) _ q332
   have q334 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q115) _ (HeckeWeil.Money.payLeaf 100 100 q322)
   have q335 := HeckeWeil.Money.payRight _ _ _ (q326 + HeckeWeil.Money.scale 2 q75) _ q334
   have q342 := fun (q318 : q319 = q320) (q321 : q322 = q115) (q323 : q322 ≤ q74) (q324 : 0 < q115) => have q331 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q329 q330 (HeckeWeil.Money.flipEq _ _ q318) :);
     have q336 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q333 q335 (HeckeWeil.Money.flipEq _ _ q321) :); have q337 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q335 (@HeckeWeil.Money.payLeft 100 _ _ _ q74 (@HeckeWeil.Money.payLeft 100 q326 q320 _ q74
     (@HeckeWeil.Money.payLeaf 0 100 q74))) q323 :); have q341 := (fun (q325 : q75 ≤ 0) => have q338 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q327 q75 (@HeckeWeil.Money.payRight 1 q319 _ q320 q75
     (@HeckeWeil.Money.payLeaf 1 1 q75))) (@HeckeWeil.Money.payZero 1 _) q325 :); have q339 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q115 (@HeckeWeil.Money.payZero 100 _)
     (@HeckeWeil.Money.payRight 100 _ q327 _ q115 q332) q324) q338 :); have q340 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q331 q336) (HeckeWeil.Money.stepLT _ _ _ q337 q339) :); (HeckeWeil.Money.crash _ q340 :) :);
     (HeckeWeil.Money.refuteLe _ _ q341 :)
   have q343 := HeckeWeil.Money.NormLemma.ticomm q114 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q344 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q345 := HeckeWeil.Money.DB.logPosLe _ _ q243 (HeckeWeil.Money.flipEq _ _ q246)
   have q346 := HeckeWeil.Money.protectCut _ q342 (HeckeWeil.Money.DB.mulScale 99 0 q74) (HeckeWeil.Money.DB.rpLog _ _ _ q343 q344) q345 (HeckeWeil.Money.DB.mulPP _ _ q288 q296)
   have q347 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q346)
   have q348 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q309 q312) q317 q347
   let q349 := HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q89 + q122)
   have q350 := HeckeWeil.Money.payScale 1774592 10 (q305 + q316 + q308) (q305 + (q349 + q255) + q308) q88 (@HeckeWeil.Money.payLeft 17745920 _ _ q308 q88 (@HeckeWeil.Money.payRight 17745920 q316 _ q305 q88
     (@HeckeWeil.Money.payLeft 17745920 q129 _ q255 q88 q124)))
   have q351 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1774592 1 _ _ q94 q317) q350 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q75 0 9 (@HeckeWeil.Money.relax _ q75 q346)))
   have q352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 17745920 _ q122 q89 q90 (@HeckeWeil.Money.payLeaf 0 17745920 q90))
   have q353 := HeckeWeil.Money.payRight _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q352)
   have q354 := HeckeWeil.Money.payRight _ _ _ q349 _ (@HeckeWeil.Money.payRight 17745920 q134 _ q79 q80 (@HeckeWeil.Money.payLeft 17745920 q81 _ q133 q80 (@HeckeWeil.Money.payLeaf 17745920 17745920 q80)))
   have q355 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q305 _ q354)
   have q356 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q308 _ q353) q355
   let q357 := HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q89 + HeckeWeil.Money.scale 0 q90)
   have q358 := HeckeWeil.Money.payRight _ _ _ q357 _ (@HeckeWeil.Money.payLeft 17745920 q79 _ q134 q78 (@HeckeWeil.Money.payLeaf 17745920 17745920 q78))
   have q359 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q305 _ q358)
   have q360 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) q346
   have q361 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q76) q360
   have q362 := HeckeWeil.Money.DB.mulPP _ _ q361 (scale_pos c.q)
   have q363 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q362)
   have q364 := HeckeWeil.Money.stepLL _ _ _ q351 (HeckeWeil.Money.payLe _ _ _ _ _ _ q356 q359 q363)
   have q365 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 49442490 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q365
   have q367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q366
   let q368 := q357 + (HeckeWeil.Money.scale 35491840 q78 + q134)
   have q369 := HeckeWeil.Money.payLeft _ _ _ q368 _ (HeckeWeil.Money.payLeft _ _ _ q304 _ q367)
   let q370 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q304
   let q371 := q370 + q368
   let q372 := q371 + q308
   have q373 := HeckeWeil.Money.payScale 5199 9510 q372 (q305 + q368 + q308) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q308 _ q369)
   have q374 := HeckeWeil.Money.payLeaf 0 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q375 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q374
   have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q375
   have q377 := HeckeWeil.Money.payRight _ _ _ q276 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q376)
   have q378 := HeckeWeil.Money.payScale 5199 4096 q372 (q371 + (q276 + (q307 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q371 _ q377)
   have q379 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
   have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 1774592 _ q271 q306 _ (@HeckeWeil.Money.payRight 1774592 _ _ q270 _ (@HeckeWeil.Money.payLeaf 1774592 1774592 _)))
   have q381 := HeckeWeil.Money.payRight _ _ _ q371 _ (HeckeWeil.Money.payRight _ _ _ q276 _ q380)
   have q382 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 1774592 _ q119 q306 q118 (@HeckeWeil.Money.payLeft 1774592 q270 _ _ q118 (@HeckeWeil.Money.payLeaf 0 1774592 q118)))
   have q383 := HeckeWeil.Money.payRight _ _ _ q371 _ (HeckeWeil.Money.payRight _ _ _ q276 _ q382)
   have q384 := HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q383 (@HeckeWeil.Money.DB.logPosLe _ q114 (@Real.exp_pos _) q295)
   let q385 := q306 + q119 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015725242 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
     (HeckeWeil.Money.payLeaf 0 17745920 q111)
   have q387 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q266 _ q386)
   let q388 := q357 + q135
   let q389 := q370 + q388
   have q390 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
   have q391 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q392 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q393 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q394 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q392 q393
   have q395 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q391 q394)
   have q396 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q395) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q397 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q396
   have q398 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q399 := HeckeWeil.Money.NormLemma.tr _ _ _ q390 (HeckeWeil.Money.NormLemma.tr _ _ _ q397 q398)
   have q400 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q399
   have q401 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q400
   have q402 := HeckeWeil.Money.NormLemma.ticomm q3 (HeckeWeil.Money.NormLemma.qp 0 9)
   have q403 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
   have q404 := HeckeWeil.Money.NormLemma.tr _ _ _ q403 (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q405 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q404
   have q406 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 10) (HeckeWeil.Money.NormLemma.tr _ _ _ q405 q398)
   have q407 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q75 (@HeckeWeil.Money.NormLemma.co₂ _ q74 q74 _ _ (@HeckeWeil.Money.NormLemma.rr q74) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q74 _)) q406
   have q408 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q407)
   have q409 := HeckeWeil.Money.NormLemma.tr _ _ _ q408 (HeckeWeil.Money.NormLemma.ti1' q77)
   have q410 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))
   have q411 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q74 * 100) (1 / 10)))) _ q410 q409
   have q412 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ (8 * A) :)
   have q413 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (8 * A)
   have q414 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q415 := HeckeWeil.Money.NormLemma.qp_mul 7 0 1999 0 15999 0 rfl
   have q416 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 8 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 8 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q414 q415)
   have q417 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q416
   have q418 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 15999
   have q419 := HeckeWeil.Money.NormLemma.tr _ _ _ q413 (HeckeWeil.Money.NormLemma.tr _ _ _ q417 q418)
   have q420 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q419)
   have q421 := HeckeWeil.Money.NormLemma.tr _ _ _ q420 (HeckeWeil.Money.NormLemma.ti1' q83)
   have q422 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q411 (HeckeWeil.Money.NormLemma.tr _ _ _ q412 q421)
   have q423 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q422 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q424 := HeckeWeil.Money.NormLemma.tr _ _ _ q423 (HeckeWeil.Money.NormLemma.rpnat q84 1)
   have q425 := HeckeWeil.Money.Translate.rpowN (Arch.fogV u + q18) 2
   have q426 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))) q18) (Nat.cast 2)) _ q425 q424
   have q427 := HeckeWeil.Money.NormLemma.tr _ (1 * q102) _ (HeckeWeil.Money.Translate.rdiv 1 (X u)) (HeckeWeil.Money.NormLemma.ti1' q102)
   have q428 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q427 (HeckeWeil.Money.NormLemma.qp_nat 15)
   have q429 := HeckeWeil.Money.NormLemma.ticomm q102 (HeckeWeil.Money.NormLemma.qp 15 0)
   have q430 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q426 (HeckeWeil.Money.NormLemma.tr _ _ _ q428 q429)
   have q431 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q401 q402) q430
   have q432 := HeckeWeil.Money.NormLemma.tr _ _ _ q431 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q3 q104) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q105 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q3 q104)))
   have q433 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q75 (@HeckeWeil.Money.NormLemma.co₂ _ q74 q74 _ _ (@HeckeWeil.Money.NormLemma.rr q74) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q74 _)) q400
   have q434 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q433)
   have q435 := HeckeWeil.Money.NormLemma.tr _ _ _ q434 (HeckeWeil.Money.NormLemma.ticomm q3 q77)
   have q436 := HeckeWeil.Money.Translate.rdiv q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)
   have q437 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q3 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q74 * 100) 0.1))) _ q436 q435
   have q443 := HeckeWeil.Money.payLeaf 0 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015725242 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q443
   have q445 := HeckeWeil.Money.payRight _ _ _ q266 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q444)
   have q446 := HeckeWeil.Money.payRight _ _ _ q389 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q445)
   have q447 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035245754 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015725242
     (Real.log 1)
   have q448 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q303 _ q447)
   let q449 := q266 + (q112 + (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q450 := HeckeWeil.Money.payLeft _ _ _ (q449 + q385) _ (HeckeWeil.Money.payLeft _ _ _ q388 _ q448)
   have q451 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q460 := fun (q452 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q453 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q455 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q452 :);
     have q456 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q453 :); have q459 := (fun (q454 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q457 := (HeckeWeil.Money.stepTL _ _ _ q456
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q454) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q455 q457) :) :); (HeckeWeil.Money.refuteLe _ _ q459 :)
   have q461 := HeckeWeil.Money.protectCut _ q460 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q462 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q451 _ _ _ (HeckeWeil.Money.Bridge.right 1) q288 q461
   have q463 := HeckeWeil.Money.payLeft _ _ _ q119 _ (HeckeWeil.Money.payLeaf 1774592 1774592 q116)
   have q464 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 1774592
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q463
   have q465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050970996 (Real.log 1) + q303) + q388) _
     (HeckeWeil.Money.payRight _ _ _ q449 _ q464)
   have q466 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050970996 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1774592 _ _ q95 q93
     (@HeckeWeil.Money.payLeaf 0 1774592 q93))
   have q467 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q466
   let q468 := q449 + q120
   have q469 := HeckeWeil.Money.payLeft _ _ _ q468 _ (HeckeWeil.Money.payLeft _ _ _ q388 _ q467)
   have q473 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q322) _ (HeckeWeil.Money.payLeaf 0 1 q115)
   have q474 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q74) _ q473
   have q475 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q115) _ (HeckeWeil.Money.payLeaf 1 1 q322)
   have q476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q74) _ q475
   have q481 := fun (q470 : q322 = q115) (q471 : q322 ≤ q74) => have q477 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q476 (HeckeWeil.Money.flipEq _ _ q470) :); have q480 := (fun (q472 : q74 < q115) =>
     have q478 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q322 q74 q476 (@HeckeWeil.Money.payLeft 1 _ _ _ q74 (@HeckeWeil.Money.payLeaf 1 1 q74)) q471) (@HeckeWeil.Money.payLt 0 _ _ _ q74 q115
     (@HeckeWeil.Money.payLeft 1 _ _ _ q74 (@HeckeWeil.Money.payLeaf 1 1 q74)) q474 q472) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q477 q478) :) :); (HeckeWeil.Money.refuteLt _ _ q480 :)
   have q482 := HeckeWeil.Money.protectCut _ q481 (HeckeWeil.Money.DB.rpLog _ _ _ q343 q344) q345
   have q483 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q115) _ _ _ (HeckeWeil.Money.Bridge.right q74) (HeckeWeil.Money.DB.mulPP _ _ q288 q296) q482
   have q484 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033471162 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834
     (Real.log 1)
   have q485 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q484)
   have q486 := HeckeWeil.Money.payLeft _ _ _ q468 _ (HeckeWeil.Money.payLeft _ _ _ q388 _ q485)
   have q487 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q487
   have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q488
   have q490 := HeckeWeil.Money.payLeft _ _ _ q388 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q489)
   let q491 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q97 + q388
   have q492 := HeckeWeil.Money.payScale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q97 + q388 + q468) (q491 + q468) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q468 _ q490)
   have q493 := HeckeWeil.Money.payLeaf 0 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q493
   have q495 := HeckeWeil.Money.payRight _ _ _ q266 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q494)
   have q496 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q495)
   have q502 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q506 := fun (q497 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q498 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q500 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q497 :); have q501 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q498 :); have q505 := (fun (q499 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q503 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q502 q499 :); have q504 := (HeckeWeil.Money.stepTT _ _ _ q500 (HeckeWeil.Money.stepTL _ _ _ q501 q503) :);
     (HeckeWeil.Money.crash _ q504 :) :); (HeckeWeil.Money.refuteLe _ _ q505 :)
   have q507 := HeckeWeil.Money.protectCut _ q506 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q508 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q451 1) HeckeWeil.Money.DB.onePos q507
   have q509 := HeckeWeil.Money.payLt _ _ _ _ _ _ q486 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q492 q496) q508
   have q510 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q465 q469 q483) q509
   have q511 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q446 q450 q462) q510
   have q512 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payRight 17745920 q110 _ q138 q108 (@HeckeWeil.Money.payRight 17745920 q109 q240 q107 q108 (HeckeWeil.Money.payLeaf 17745920 17745920 q108)))
   have q513 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q512)
   have q514 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017499834 17745920 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q515 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q514
   have q516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q515
   have q517 := HeckeWeil.Money.payLeft _ _ _ q388 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q516)
   let q518 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035245754
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q97
   have q519 := HeckeWeil.Money.payScale 17745920 1 (q491 + q141) (q518 + q388 + q141) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q141 _ q517)
   have q520 := HeckeWeil.Money.payRight _ _ _ q357 _ (@HeckeWeil.Money.payRight 17745920 q134 _ q79 q86 (@HeckeWeil.Money.payRight 17745920 q133 _ q81 q86 (@HeckeWeil.Money.payLeaf 0 17745920 q86)))
   have q521 := HeckeWeil.Money.payLeft _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q518 _ q520)
   let q524 := HeckeWeil.Money.scale 2 q103
   let q526 := HeckeWeil.Money.scale 2 q85
   let q527 := HeckeWeil.Money.scale 0 q104
   have q528 := HeckeWeil.Money.payLeft _ _ _ (q524 + q527) _ (HeckeWeil.Money.payLeaf 2 2 q85)
   let q529 := HeckeWeil.Money.scale 4 q85
   have q530 := HeckeWeil.Money.payRight _ _ _ q529 _ (@HeckeWeil.Money.payLeft 2 q524 _ q527 q103 (@HeckeWeil.Money.payLeaf 2 2 q103))
   have q536 := fun (q522 : q104 = q104) (q523 : q524 < q104) => have q531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q526 q104 (@HeckeWeil.Money.payRight 2 _ _ q524 q104 (@HeckeWeil.Money.payLeaf 0 2 q104)))
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q528 q530) (HeckeWeil.Money.weakenEq _ _ q522) :); have q532 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q103 q530) (@HeckeWeil.Money.payRight 1 _ _ q529 q104
     (@HeckeWeil.Money.payRight 1 q527 _ q524 q104 (@HeckeWeil.Money.payLeaf 0 1 q104))) q523 :); have q535 := (fun (q525 : q526 < q104) => have q533 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q85
     (@HeckeWeil.Money.payLeft 2 q526 q529 _ q85 (HeckeWeil.Money.payLeaf 2 2 q85))) (@HeckeWeil.Money.payRight 1 _ _ q526 q104 (@HeckeWeil.Money.payRight 1 _ _ q524 q104 (@HeckeWeil.Money.payLeaf 1 1 q104))) q525 :);
     have q534 := (HeckeWeil.Money.stepLT _ _ _ q531 (HeckeWeil.Money.stepTT _ _ _ q532 q533) :); (HeckeWeil.Money.crash _ q534 :) :); (HeckeWeil.Money.refuteLt _ _ q535 :)
   let q538 := Real.log q103
   let q539 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q538
   have q544 := fun (q537 : q539 < q108) (q540 : 0 < q104) => have q543 := (fun (q541 : q104 ≤ q524) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q104 q108 (HeckeWeil.Money.Bridge.right q104) _ q524 q539
     (@HeckeWeil.Money.Bridge.dyadic _ q103 q538 (@HeckeWeil.Money.Bridge.right q103) 1) q540 q541) q537 :); (HeckeWeil.Money.refuteLe _ _ q543 :)
   let q546 := q93 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q547 := HeckeWeil.Money.scale 340282366920938463463374607431768211456 q546
   let q554 := HeckeWeil.Money.scale 10 q88
   let q555 := HeckeWeil.Money.scale 1 q94
   let q557 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q93
   let q559 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q118
   let q563 := Real.log q102
   let q577 := -q88
   let q579 := HeckeWeil.Money.scale 8872960 q90
   let q580 := HeckeWeil.Money.scale 8872960 q78
   let q581 := HeckeWeil.Money.scale 8872960 q563
   let q582 := HeckeWeil.Money.scale 8872960 q80 + q581
   let q583 := q579 + q580 + q582
   let q584 := HeckeWeil.Money.scale 887296 q94
   have q585 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 8872960 8872960 q88)
   have q586 := HeckeWeil.Money.payLeft _ _ _ q583 _ (HeckeWeil.Money.payRight _ _ _ q584 _ q585)
   let q587 := HeckeWeil.Money.scale 8872960 q74 + HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q588 := HeckeWeil.Money.scale 3019311830394810148771984356757782069520629760 q93
   let q589 := HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118 (Real.log 1) + q588
   let q590 := HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106662153790 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q589
   let q591 := HeckeWeil.Money.scale 30193118303948101487719843567577820695197424640000000000000000000000000000000000000000000000000000003019311830394810148771984356757782069520629760 1 + q587 + q590
   let q592 := HeckeWeil.Money.scale 8872960 q538
   let q593 := HeckeWeil.Money.scale 8872960 q106
   let q594 := HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q593
   let q595 := q592 + q594
   let q596 := HeckeWeil.Money.scale 8872960 q108
   let q597 := HeckeWeil.Money.scale 8872960 q111
   let q598 := q597 + HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
   let q599 := q596 + q598
   let q600 := q595 + q599
   let q601 := HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 q118
   let q602 := HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 q116 + q601
   let q603 := HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q602
   let q604 := q603 + (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q605 := q600 + q604
   have q606 := HeckeWeil.Money.payLeft _ _ _ q605 _ (HeckeWeil.Money.payRight _ _ _ q591 _ q586)
   let q607 := HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q89
   let q608 := q584 + q607
   have q609 := HeckeWeil.Money.payRight _ _ _ q608 _ (@HeckeWeil.Money.payLeft 8872960 _ _ q582 q90 (@HeckeWeil.Money.payLeft 8872960 q579 q122 q580 q90 (@HeckeWeil.Money.payLeaf 8872960 8872960 q90)))
   have q610 := HeckeWeil.Money.payLeft _ _ _ q605 _ (HeckeWeil.Money.payRight _ _ _ q591 _ q609)
   let q612 := q122 + q580
   have q613 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8872960 q80) _ (HeckeWeil.Money.payLeaf 0 8872960 q563)
   have q614 := HeckeWeil.Money.payRight _ _ _ q608 _ (HeckeWeil.Money.payRight _ _ _ q612 _ q613)
   have q615 := HeckeWeil.Money.payLeft _ _ _ q605 _ (HeckeWeil.Money.payRight _ _ _ q591 _ q614)
   have q616 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 8872960 q74)
   have q617 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193118303948101487719843567577820695197424640000000000000000000000000000000000000000000000000000003019311830394810148771984356757782069520629760 1) _ q616
   let q618 := q612 + (HeckeWeil.Money.scale 8872960 q80 + HeckeWeil.Money.scale 0 q563)
   let q619 := q608 + q618
   have q620 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payLeft _ _ _ q590 _ q617)
   have q621 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q605 _ q620)
   have q623 := HeckeWeil.Money.payLeaf 3019311830394810148771984356757782069520629760 30193118303948101487719843567577820695197424640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   let q624 := q326 + HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q625 := HeckeWeil.Money.payLeft _ _ _ q590 _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q623)
   have q626 := HeckeWeil.Money.payLeft _ _ _ q605 _ (HeckeWeil.Money.payLeft _ _ _ q619 _ q625)
   let q627 := HeckeWeil.Money.scale 3019311830394810148771984356757782069520629760 1 + q624
   let q628 := q627 + q590 + q619
   let q629 := q628 + q605
   have q630 := HeckeWeil.Money.payScale 3019311830394810148771984356757782069519742464 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q629
     (HeckeWeil.Money.scale 30193118303948101487719843567577820695197424640000000000000000000000000000000000000000000000000000003019311830394810148771984356757782069520629760 1 + q624 + q590 + q619 + q605) 1 q626
   have q631 := HeckeWeil.Money.payLeaf 3019311830394810148771984356757782069519742464 3019311830394810148771984356757782069519742464
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q632 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3019311830394810148771984356757782069520629760 1) _ (HeckeWeil.Money.payRight _ _ _ q326 _ q631)
   have q633 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payLeft _ _ _ q590 _ q632)
   have q634 := HeckeWeil.Money.payScale 3019311830394810148771984356757782069519742464 1 q629
     (HeckeWeil.Money.scale 3019311830394810148771984356757782069520629760 1 + (q326 + HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q590 + q619 + q605)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q605 _ q633)
   have q637 := HeckeWeil.Money.payLeaf 3019311830394810148771984356757782069519742464 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q638 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q637
   have q639 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q638
   have q640 := HeckeWeil.Money.payRight _ _ _ q600 _ (HeckeWeil.Money.payRight _ _ _ q603 _ q639)
   have q642 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118 3019311830394810148771984356757782069501109248
     (Real.log 1)
   have q643 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106662153790 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q588 _ q642)
   have q644 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q643)
   let q645 := q603 + (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q646 := HeckeWeil.Money.payLeft _ _ _ (q600 + q645) _ q644
   have q648 := HeckeWeil.Money.payRight _ _ _ q595 _ (@HeckeWeil.Money.payRight 8872960 _ q598 q596 _ (@HeckeWeil.Money.payRight 8872960 _ _ q597 _ (@HeckeWeil.Money.payLeaf 0 8872960 _)))
   have q649 := HeckeWeil.Money.payRight _ _ _ (q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106662153790 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277476514366
     (Real.log 1) + q588)) + q619) _ (HeckeWeil.Money.payLeft _ _ _ q645 _ q648)
   have q650 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277476514366 8872960 (Real.log 1)
   have q651 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106662153790 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q588 _ q650)
   have q652 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q651)
   let q653 := q597 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
   let q654 := q596 + q653
   let q655 := q595 + q654
   have q656 := HeckeWeil.Money.payLeft _ _ _ (q655 + q645) _ q652
   have q657 := HeckeWeil.Money.payLeaf 0 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
   have q658 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q657
   have q659 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q658
   have q660 := HeckeWeil.Money.payRight _ _ _ q655 _ (HeckeWeil.Money.payRight _ _ _ q603 _ q659)
   let q661 := HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277485387326 (Real.log 1) + q588
   have q662 := HeckeWeil.Money.payRight _ _ _ (q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106662153790 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q661) + q619) _ q660
   have q663 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q656 (HeckeWeil.Money.payNeg _ _ _ _ q662)
   have q666 := HeckeWeil.Money.payLeaf 0 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q667 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q666
   have q668 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q667
   have q669 := HeckeWeil.Money.payRight _ _ _ q655 _ (HeckeWeil.Money.payRight _ _ _ q603 _ q668)
   let q670 := q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106653280830 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q661) + q619
   let q671 := q655 + (q603 + (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q672 := HeckeWeil.Money.payScale 8872960 1 (q670 + (q655 + (q603 + (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q670 + q671) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q670 _ q669)
   have q673 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106653280830 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q674 := HeckeWeil.Money.payRight _ _ _ q627 _ (HeckeWeil.Money.payLeft _ _ _ q661 _ q673)
   have q675 := HeckeWeil.Money.payLeft _ _ _ q671 _ (HeckeWeil.Money.payLeft _ _ _ q619 _ q674)
   have q676 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q658
   have q677 := HeckeWeil.Money.payRight _ _ _ q655 _ (HeckeWeil.Money.payRight _ _ _ q603 _ q676)
   have q679 := HeckeWeil.Money.payLeft _ _ _ q654 _ (@HeckeWeil.Money.payRight 8872960 _ q594 q592 _ (@HeckeWeil.Money.payLeft 8872960 _ _ q593 _ (@HeckeWeil.Money.payLeaf 0 8872960 _)))
   let q680 := q603 + (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q681 := HeckeWeil.Money.payRight _ _ _ q670 _ (HeckeWeil.Money.payLeft _ _ _ q680 _ q679)
   have q682 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106653280830 35491840 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q683 := HeckeWeil.Money.payRight _ _ _ q627 _ (HeckeWeil.Money.payLeft _ _ _ q661 _ q682)
   let q684 := q592 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q593) + q654
   let q685 := q684 + q680
   have q686 := HeckeWeil.Money.payLeft _ _ _ q685 _ (HeckeWeil.Money.payLeft _ _ _ q619 _ q683)
   have q687 := HeckeWeil.Money.payScale 8872960 4 (q670 + q685)
     (q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106688772670 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q661) + q619 + q685) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q686
   have q688 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277485387326 8872960 (Real.log 1)
   have q689 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106688772670 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q588 _ q688)
   have q690 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q689)
   have q691 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q687 (HeckeWeil.Money.payLeft _ _ _ q685 _ q690)
   have q693 := HeckeWeil.Money.payLeft _ _ _ q618 _ (@HeckeWeil.Money.payRight 887296 _ q607 q584 _ (@HeckeWeil.Money.payLeft 887296 _ _ q89 _ (@HeckeWeil.Money.payLeaf 0 887296 _)))
   let q694 := HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277494260286 (Real.log 1) + q588
   let q695 := q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106688772670 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q694)
   have q696 := HeckeWeil.Money.payLeft _ _ _ q685 _ (HeckeWeil.Money.payRight _ _ _ q695 _ q693)
   have q697 := HeckeWeil.Money.payLeaf 0 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q698 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q697
   have q699 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q698
   have q700 := HeckeWeil.Money.payRight _ _ _ q684 _ (HeckeWeil.Money.payRight _ _ _ q603 _ q699)
   let q701 := q584 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q89)
   let q702 := q701 + q618
   let q703 := q695 + q702
   let q704 := q603 + (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q705 := q684 + q704
   let q706 := q703 + q705
   have q707 := HeckeWeil.Money.payScale 887296 2 (q703 + q685) q706 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q703 _ q700)
   have q708 := HeckeWeil.Money.payLeaf 887296 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q709 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q708
   have q710 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q709
   have q711 := HeckeWeil.Money.payRight _ _ _ q684 _ (HeckeWeil.Money.payRight _ _ _ q603 _ q710)
   have q712 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q707 (HeckeWeil.Money.payRight _ _ _ q703 _ q711)
   have q715 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106688772670 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q716 := HeckeWeil.Money.payRight _ _ _ q627 _ (HeckeWeil.Money.payLeft _ _ _ q694 _ q715)
   have q717 := HeckeWeil.Money.payLeft _ _ _ q705 _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q716)
   have q718 := HeckeWeil.Money.payScale 887296 2 q706 (q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106690547262
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q694) + q702 + q705) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q717
   have q719 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277494260286 887296 (Real.log 1)
   have q720 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106690547262 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q588 _ q719)
   have q721 := HeckeWeil.Money.payLeft _ _ _ q702 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q720)
   have q722 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q718 (HeckeWeil.Money.payLeft _ _ _ q705 _ q721)
   have q724 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q593) _ (HeckeWeil.Money.payLeaf 0 8872960 q538)
   have q725 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payLeft _ _ _ q654 _ q724)
   let q726 := q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106690547262 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277495147582 (Real.log 1) + q588))
   let q727 := q726 + q702
   have q728 := HeckeWeil.Money.payLeaf 0 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
   let q729 := HeckeWeil.Money.scale 0 q538
   have q730 := HeckeWeil.Money.payRight _ _ _ q729 _ (HeckeWeil.Money.payLeft _ _ _ q593 _ q728)
   have q731 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payLeft _ _ _ q654 _ q730)
   have q732 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q727 _ q731) (@HeckeWeil.Money.payLeft 8872960 q727 _ _ q563 (@HeckeWeil.Money.payRight 8872960 q702 _ q726 q563
     (@HeckeWeil.Money.payRight 8872960 q618 _ q701 q563 (HeckeWeil.Money.payRight _ _ _ q612 _ q613))))
   have q734 := HeckeWeil.Money.payLeft _ _ _ q654 _ (@HeckeWeil.Money.payRight 8872960 _ q594 q729 q106 (@HeckeWeil.Money.payRight 8872960 q235 q593 _ q106 (@HeckeWeil.Money.payLeaf 0 8872960 q106)))
   let q735 := q726 + (q701 + (q612 + q582))
   have q736 := HeckeWeil.Money.payRight _ _ _ q735 _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q734)
   have q737 := HeckeWeil.Money.payLeft _ _ _ q653 _ (HeckeWeil.Money.payLeaf 8872960 8872960 q108)
   let q738 := q729 + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q235)
   have q739 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payRight _ _ _ q738 _ q737)
   have q740 := HeckeWeil.Money.payRight _ _ _ q701 _ (@HeckeWeil.Money.payRight 8872960 q582 _ q612 q80 (@HeckeWeil.Money.payLeft 8872960 _ q81 q581 q80 (@HeckeWeil.Money.payLeaf 8872960 8872960 q80)))
   have q741 := HeckeWeil.Money.payLeft _ _ _ (q738 + (q109 + q653) + q704) _ (HeckeWeil.Money.payRight _ _ _ q726 _ q740)
   have q742 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q735 _ q739) q741
   have q744 := HeckeWeil.Money.payRight _ _ _ q738 _ (@HeckeWeil.Money.payRight 8872960 _ q653 q109 q111 (@HeckeWeil.Money.payLeft 8872960 q258 q597 _ q111 (@HeckeWeil.Money.payLeaf 0 8872960 q111)))
   let q745 := q612 + (q81 + q581)
   let q746 := q726 + (q701 + q745)
   have q747 := HeckeWeil.Money.payRight _ _ _ q746 _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q744)
   have q748 := HeckeWeil.Money.payLeaf 0 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
   have q749 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q258 _ q748)
   have q750 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payRight _ _ _ q738 _ q749)
   let q751 := q109 + (q258 + HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)))
   have q752 := HeckeWeil.Money.payLeft _ _ _ q751 _ (@HeckeWeil.Money.payRight 8872960 _ q594 q729 q106 (@HeckeWeil.Money.payRight 8872960 q235 q593 _ q106 (@HeckeWeil.Money.payLeaf 0 8872960 q106)))
   have q753 := HeckeWeil.Money.payRight _ _ _ q746 _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q752)
   have q754 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q746 _ q750) q753
   let q758 := q729 + q594
   let q759 := q758 + q751
   have q760 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999614864388175657503140745212953372746138455662654 3019311830394810148771984356757782069519742464
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q761 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 q116 + q270) _ q760
   have q762 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q761
   have q763 := HeckeWeil.Money.payRight _ _ _ q746 _ (HeckeWeil.Money.payRight _ _ _ q759 _ q762)
   have q764 := HeckeWeil.Money.payLeaf 0 3019311830394810148771984356757782069519742464 q118
   have q765 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 q116) _ q764
   have q766 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q765
   have q767 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q766
   have q768 := HeckeWeil.Money.payRight _ _ _ q746 _ (HeckeWeil.Money.payRight _ _ _ q759 _ q767)
   have q769 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999614864388175657503140745212953372746138455662654 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 3019311830394810148771984356757782069519742464 _ _ q270 q116
     (@HeckeWeil.Money.payLeaf 3019311830394810148771984356757782069519742464 3019311830394810148771984356757782069519742464 q116))
   have q770 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q769
   have q771 := HeckeWeil.Money.payRight _ _ _ q746 _ (HeckeWeil.Money.payRight _ _ _ q759 _ q770)
   have q773 := HeckeWeil.Money.payRight _ _ _ q726 _ (@HeckeWeil.Money.payLeft 887296 _ q701 q745 q94 (@HeckeWeil.Money.payLeft 887296 _ q584 _ q94 (@HeckeWeil.Money.payLeaf 0 887296 q94)))
   let q774 := HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 q116
   let q775 := HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999614864388175657503140745212953372746138455662654 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q774 + q270)
   let q776 := q759 + (q775 + (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q777 := HeckeWeil.Money.payLeaf 0 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q778 := HeckeWeil.Money.scale 0 q94
   have q779 := HeckeWeil.Money.payRight _ _ _ q778 _ (HeckeWeil.Money.payLeft _ _ _ q89 _ q777)
   have q780 := HeckeWeil.Money.payRight _ _ _ q726 _ (HeckeWeil.Money.payLeft _ _ _ q745 _ q779)
   have q781 := HeckeWeil.Money.payLeaf 3019311830394810148771984356757782069520629760 887296 q93
   have q782 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277495147582 (Real.log 1)) _ q781
   have q783 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106690547262 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q782
   let q784 := q778 + q607 + q745
   have q785 := HeckeWeil.Money.payLeft _ _ _ q784 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q783)
   have q786 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q780) (HeckeWeil.Money.payLeft _ _ _ q776 _ q785)
   let q788 := HeckeWeil.Money.scale 3019311830394810148771984356757782069521517056 q93
   let q789 := HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277495147582 (Real.log 1) + q788
   let q790 := q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106690547262 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q789)
   have q791 := HeckeWeil.Money.payRight _ _ _ q790 _ (@HeckeWeil.Money.payLeft 8872960 _ _ q745 q88 (@HeckeWeil.Money.payRight 8872960 _ q607 q778 q88 q585))
   let q792 := HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 8872960 q88
   let q793 := q790 + (q778 + q792 + q745) + q776
   have q794 := HeckeWeil.Money.payScale 887296 10 q793 (q790 + q784 + q776) q88 (HeckeWeil.Money.payLeft _ _ _ q776 _ q791)
   have q795 := HeckeWeil.Money.payRight _ _ _ q790 _ (@HeckeWeil.Money.payLeft 887296 _ _ q745 q94 (@HeckeWeil.Money.payLeft 887296 q778 q584 q792 q94 (@HeckeWeil.Money.payLeaf 0 887296 q94)))
   let q796 := q584 + q792
   have q797 := HeckeWeil.Money.payScale 887296 1 q793 (q790 + (q796 + q745) + q776) q94 (HeckeWeil.Money.payLeft _ _ _ q776 _ q795)
   have q800 := HeckeWeil.Money.payRight _ _ _ q796 _ (@HeckeWeil.Money.payLeft 8872960 _ q612 q582 q90 (@HeckeWeil.Money.payLeft 8872960 q579 q122 q580 q90 (@HeckeWeil.Money.payLeaf 8872960 8872960 q90)))
   have q801 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payRight _ _ _ q790 _ q800)
   have q802 := HeckeWeil.Money.payRight _ _ _ q796 _ (@HeckeWeil.Money.payRight 8872960 q582 _ q612 q80 (@HeckeWeil.Money.payLeft 8872960 _ q81 q581 q80 (@HeckeWeil.Money.payLeaf 8872960 8872960 q80)))
   have q803 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payRight _ _ _ q790 _ q802)
   have q804 := HeckeWeil.Money.payRight _ _ _ q796 _ (@HeckeWeil.Money.payLeft 8872960 _ _ q582 q78 (@HeckeWeil.Money.payRight 8872960 q580 q79 q579 q78 (@HeckeWeil.Money.payLeaf 8872960 8872960 q78)))
   have q805 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payRight _ _ _ q790 _ q804)
   let q807 := q796 + (q579 + q79 + q582)
   have q808 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106674066432 16480830 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q809 := HeckeWeil.Money.payRight _ _ _ q627 _ (HeckeWeil.Money.payLeft _ _ _ q789 _ q808)
   have q810 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payLeft _ _ _ q807 _ q809)
   let q811 := q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106674066432 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q789)
   let q812 := q811 + q807
   let q813 := q812 + q776
   have q814 := HeckeWeil.Money.payScale 1733 9510 q813 (q790 + q807 + q776) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q810
   have q815 := HeckeWeil.Money.payLeaf 1774592 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q816 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q815
   have q817 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q816
   have q818 := HeckeWeil.Money.payRight _ _ _ q759 _ (HeckeWeil.Money.payRight _ _ _ q775 _ q817)
   have q819 := HeckeWeil.Money.payScale 1733 4096 q813 (q812 + (q759 + (q775 + (HeckeWeil.Money.scale 6038623660789620297543968713515564139039484928 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q812 _ q818)
   have q820 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999614864388175657503140745212953372746138455662654 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q774 _ q764)
   have q821 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q820
   have q822 := HeckeWeil.Money.payRight _ _ _ q812 _ (HeckeWeil.Money.payRight _ _ _ q759 _ q821)
   have q826 := HeckeWeil.Money.payRight _ _ _ q758 _ (@HeckeWeil.Money.payRight 8872960 _ q598 q109 q111 (@HeckeWeil.Money.payLeft 8872960 q258 q597 _ q111 (@HeckeWeil.Money.payLeaf 0 8872960 q111)))
   let q827 := q774 + q601
   have q828 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999614864388175657503140745212953372746138455662654 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q827 + (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q826
   let q829 := q796 + q583
   let q830 := q811 + q829
   let q832 := q758 + (q109 + q598)
   have q833 := HeckeWeil.Money.payLeaf 0 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999614864388175657503140745212953372746138455662654 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q834 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
     (HeckeWeil.Money.payLeft _ _ _ q827 _ q833)
   have q835 := HeckeWeil.Money.payRight _ _ _ q830 _ (HeckeWeil.Money.payRight _ _ _ q832 _ q834)
   have q836 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999620903011836447123438289181666888310277495147582 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999614864388175657503140745212953372746138455662654
     (Real.log 1)
   have q837 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106674066432 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q788 _ q836)
   have q838 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q837)
   have q839 := HeckeWeil.Money.payLeft _ _ _ (q832 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q827 + (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q838
   have q840 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 3019311830394810148771984356757782069519742464 _ q774 q601 q116
     (@HeckeWeil.Money.payLeaf 3019311830394810148771984356757782069519742464 3019311830394810148771984356757782069519742464 q116))
   have q841 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q840
   have q842 := HeckeWeil.Money.payRight _ _ _ (q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106674066432 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132710399999999999999999999999999999999999999999999999999999999235767400012104626579034394620261056415950810236
     (Real.log 1) + q788)) + q829) _ (HeckeWeil.Money.payRight _ _ _ q832 _ q841)
   have q843 := HeckeWeil.Money.payLeaf 3019311830394810148771984356757782069521517056 3019311830394810148771984356757782069519742464 q93
   have q844 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285931760246646623899502532662132710399999999999999999999999999999999999999999999999999999999235767400012104626579034394620261056415950810236 (Real.log 1)) _ q843
   have q845 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106674066432 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q844
   have q846 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q845)
   let q847 := q832 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q602 + (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q850 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118
     (Real.log 1)
   have q851 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660789620297543968713515564139041259520 q93) _ q850
   have q852 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106674066432 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q851
   have q853 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q852)
   have q854 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106674066432 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q855 := HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118
     (Real.log 1) + HeckeWeil.Money.scale 6038623660789620297543968713515564139041259520 q93
   have q856 := HeckeWeil.Money.payRight _ _ _ q627 _ (HeckeWeil.Money.payLeft _ _ _ q855 _ q854)
   have q857 := HeckeWeil.Money.payLeft _ _ _ q847 _ (HeckeWeil.Money.payLeft _ _ _ q829 _ q856)
   let q858 := q627 + (HeckeWeil.Money.scale 87112285931760246646623899502532662132710399999999999999999999999999999999999999999999999999999999622239314302640325621848392285257161314649471550 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q855) + q829
   have q859 := HeckeWeil.Money.payScale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118 1
     (q627 + (HeckeWeil.Money.scale 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106674066432 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q855) + q829 + q847) (q858 + q847) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q857
   have q860 := HeckeWeil.Money.payLeaf 0 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q861 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3019311830394810148771984356757782069519742464 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8872960 (Real.log
     (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 8872960 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
     (HeckeWeil.Money.payLeft _ _ _ q602 _ q860)
   have q862 := HeckeWeil.Money.payRight _ _ _ q858 _ (HeckeWeil.Money.payRight _ _ _ q832 _ q861)
   let q864 := HeckeWeil.Money.scale 0 1 + q624
   have q865 := HeckeWeil.Money.payLeaf 3019311830394810148771984356757782069520629760 3019311830394810148771984356757782069520629760 q93
   have q866 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 43556142965880123323311949751266331066355199999999999999999999999999999999999999999999999999999999617883700006052313289517197310130528207975405118 (Real.log 1)) _ q865
   have q867 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285931760246646623899502532662132710400000000000000000000000000000000000000000000000000000000008711228593176024664662389950253266213290080830 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q866
   have q868 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payRight _ _ _ q864 _ q867)
   let q869 := q832 + q604
   have q870 := HeckeWeil.Money.payLeaf 0 3019311830394810148771984356757782069520629760 1
   have q871 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285931760246646623899502532662132710400000000000000000000000000000000000000000000000000000000008711228593176024664662389950253266213290080830 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q855) _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q870)
   have q872 := HeckeWeil.Money.payLeft _ _ _ q869 _ (HeckeWeil.Money.payLeft _ _ _ q829 _ q871)
   have q873 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q869 _ q868) q872
   have q874 := HeckeWeil.Money.payLeaf 87112285931760246646623899502532662132710399999999999999999999999999999999999999999999999999999999622239314302640325621848392285257161314649471550 386471914290535699042813997664996104898640609280
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q875 := HeckeWeil.Money.payRight _ _ _ q627 _ (HeckeWeil.Money.payLeft _ _ _ q855 _ q874)
   have q876 := HeckeWeil.Money.payLeft _ _ _ q869 _ (HeckeWeil.Money.payLeft _ _ _ q829 _ q875)
   let q877 := q858 + q869
   have q878 := HeckeWeil.Money.payScale 3019311830394810148771984356757782069520629760 128 q877
     (q627 + (HeckeWeil.Money.scale 87112285931760246646623899502532662132710400000000000000000000000000000000000000000000000000000000008711228593176024664662389950253266213290080830 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q855) + q829 + q869) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q876
   have q879 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q873 (HeckeWeil.Money.payNeg _ _ _ _ q878)
   let q880 := HeckeWeil.Money.scale 87112285931760246646623899502532662132710400000000000000000000000000000000000000000000000000000000008711228593176024664662389950253266213290080830 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q589
   have q881 := HeckeWeil.Money.payScale 8872960 340282366920938463463374607431768211456 (q864 + q880 + q829 + q869) q877 q546 q879
   have q882 := HeckeWeil.Money.payLeft _ _ _ q869 _ (@HeckeWeil.Money.payLeft 8872960 _ _ q829 q74 (@HeckeWeil.Money.payLeft 8872960 q864 _ q880 q74 (@HeckeWeil.Money.payRight 8872960 q624 q587 _ q74 q616)))
   let q884 := HeckeWeil.Money.scale 0 1 + q587
   let q885 := q884 + q880 + q829
   have q886 := HeckeWeil.Money.payRight _ _ _ q885 _ (@HeckeWeil.Money.payLeft 8872960 _ q832 q604 q108 (@HeckeWeil.Money.payRight 8872960 q599 _ q758 q108 (@HeckeWeil.Money.payLeft 8872960 q596 q109 q598 q108
     (HeckeWeil.Money.payLeaf 8872960 8872960 q108))))
   have q887 := HeckeWeil.Money.payLeft _ _ _ q829 _ (@HeckeWeil.Money.payRight 8872960 q880 _ q884 _ (@HeckeWeil.Money.payLeft 8872960 _ _ q589 _
     (@HeckeWeil.Money.payLeaf 87112285931760246646623899502532662132710400000000000000000000000000000000000000000000000000000000008711228593176024664662389950253266213290080830 8872960 _)))
   let q888 := q758 + q599 + q604
   let q889 := q884 + (HeckeWeil.Money.scale 87112285931760246646623899502532662132710400000000000000000000000000000000000000000000000000000000008711228593176024664662389950253266213298953790 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q589) + q829
   have q890 := HeckeWeil.Money.payScale 8872960 1 (q885 + q888) (q889 + q888) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q888 _ q887)
   have q891 := HeckeWeil.Money.payRight _ _ _ q889 _ (@HeckeWeil.Money.payLeft 8872960 _ q600 q604 q538 (@HeckeWeil.Money.payLeft 8872960 q758 q595 q599 q538 (@HeckeWeil.Money.payLeft 8872960 q729 q592 q594 q538
     (HeckeWeil.Money.payLeaf 0 8872960 q538))))
   have q893 := HeckeWeil.Money.payLeft _ _ _ q829 _ (@HeckeWeil.Money.payRight 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106636800000 q590 _ q884 _
     (@HeckeWeil.Money.payLeft 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106636800000 _ _ q589 _
     (@HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106662153790 43556142965880123323311949751266331066355200000000000000000000000000000000000000000000000000000000004355614296588012332331194975126633106636800000 _)))
   let q894 := q884 + q590 + q829 + q605
   have q895 := HeckeWeil.Money.payScale 4355614296588012332331194975126633106635520000000000000000000000000000000000000000000000000000000000435561429658801233233119497512663310663680 10000 q894 (q889 + q605) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q605 _ q893)
   have q896 := HeckeWeil.Money.payLeft _ _ _ q829 _ (@HeckeWeil.Money.payLeft 30193118303948101487719843567577820695197424640000000000000000000000000000000000000000000000000000003019311830394810148771984356757782069520629760 q884 _ q590 _
     (@HeckeWeil.Money.payLeft 30193118303948101487719843567577820695197424640000000000000000000000000000000000000000000000000000003019311830394810148771984356757782069520629760 _ _ q587 _
     (@HeckeWeil.Money.payLeaf 0 30193118303948101487719843567577820695197424640000000000000000000000000000000000000000000000000000003019311830394810148771984356757782069520629760 _)))
   have q897 := HeckeWeil.Money.payScale 4355614296588012332331194975126633106635520000000000000000000000000000000000000000000000000000000000435561429658801233233119497512663310663680 6932 q894 (q591 + q829 + q605) 1
     (HeckeWeil.Money.payLeft _ _ _ q605 _ q896)
   have q902 := fun (q545 : q547 ≤ q74) (q548 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q549 : q116 ≤ q93) (q550 : Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q551 : q78 < q111) (q552 : q78 = q90 + q80) (q553 : q554 = q555) (q556 : q94 = q557) (q558 : q116 = q559) (q560 : q111 = Real.log (HeckeWeil.Money.NormLemma.qp 0 9) + q106)
     (q561 : q106 = q108 + q80) (q562 : q538 = Real.log (HeckeWeil.Money.NormLemma.qp 15 0) + q563) (q564 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q118) (q565 : HeckeWeil.Money.scale 9510 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q566 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q567 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q568 : Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q569 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q570 : Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (q571 : HeckeWeil.Money.scale 10000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q572 : Real.log 1 = 0) (q573 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q574 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q575 : q563 = -q74) (q576 : q90 = q577) => have q611 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q606) q610 (HeckeWeil.Money.flipEq _ _ q576) :); have q622 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q615 q621
     (HeckeWeil.Money.weakenEq _ _ q575) :); have q635 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q630 q634 (@HeckeWeil.Money.flipEq _ _ q574) :); have q636 := (HeckeWeil.Money.stepLL _ _ _ q611 (HeckeWeil.Money.stepLL _ _ _ q622 q635) :);
     have q641 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q605 _ q633) (HeckeWeil.Money.payRight _ _ _ q628 _ q640) (@HeckeWeil.Money.flipEq _ _ q573) :); have q647 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 3019311830394810148771984356757782069501109248 _) q646 (HeckeWeil.Money.flipEq _ _ q572) :); have q664 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q649 q663 (@HeckeWeil.Money.weakenEq _ _ q570) :);
     have q665 := (HeckeWeil.Money.stepLL _ _ _ q641 (HeckeWeil.Money.stepLL _ _ _ q647 q664) :); have q678 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q672 q675) (HeckeWeil.Money.payRight _ _ _ q670 _ q677)
     (@HeckeWeil.Money.flipEq _ _ q569) :); have q692 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q681 q691 (@HeckeWeil.Money.weakenEq _ _ q568) :); have q713 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q696 q712
     (@HeckeWeil.Money.weakenEq _ _ q567) :); have q714 := (HeckeWeil.Money.stepLL _ _ _ q678 (HeckeWeil.Money.stepLL _ _ _ q692 q713) :); have q723 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q703 _ q711) q722
     (@HeckeWeil.Money.weakenEq _ _ q566) :); have q733 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q727 _ q725) q732 (@HeckeWeil.Money.weakenEq q538 _ q562) :);
     have q743 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q736 q742 (@HeckeWeil.Money.weakenEq q106 _ q561) :); have q755 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q747 q754 (@HeckeWeil.Money.weakenEq q111 _ q560) :);
     have q756 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q723 q733) (HeckeWeil.Money.stepLL _ _ _ q743 q755) :); have q757 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q636 q665)
     (HeckeWeil.Money.stepLL _ _ _ q714 q756) :); have q772 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q763 q768) q771 (HeckeWeil.Money.flipEq _ _ q558) :); have q787 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q776 _ q773) q786 (HeckeWeil.Money.weakenEq _ _ q556) :); have q798 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q794 q797 (HeckeWeil.Money.weakenEq _ _ q553) :); have q799 := (HeckeWeil.Money.stepLL _ _ _ q772
     (HeckeWeil.Money.stepLL _ _ _ q787 q798) :); have q806 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q801 q803) q805 (@HeckeWeil.Money.flipEq q78 _ q552) :); have q823 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 3019311830394810148771984356757782069519742464 _ _ q812 _ (@HeckeWeil.Money.payRight 3019311830394810148771984356757782069519742464 _ _ q759 _
     (@HeckeWeil.Money.payRight 3019311830394810148771984356757782069519742464 _ _ q775 _ q639))) q822 q564 :); have q824 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q814 q819 q565) q823 :);
     have q825 := (HeckeWeil.Money.stepLL _ _ _ q799 (HeckeWeil.Money.stepLL _ _ _ q806 q824) :); have q831 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8872960 _ q812 _ q78
     (@HeckeWeil.Money.payRight 8872960 _ q807 q811 q78 q804)) (HeckeWeil.Money.payRight _ _ _ q830 _ q828) q551 :); have q848 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q842 (HeckeWeil.Money.payLeft _ _ _ q847 _ q846) q549 :);
     have q849 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q835 q839 q550) q848 :); have q863 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q847 _ q853)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q859 q862) q548 :); have q883 := (HeckeWeil.Money.stepTL _ _ _ q863 (HeckeWeil.Money.payLe _ _ _ _ _ _ q881 q882 q545) :); have q901 := (fun (q578 : q108 ≤ q539) =>
     have q892 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q886 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q890 q891) q578 :); have q898 := (HeckeWeil.Money.stepLT _ _ _ q892 (HeckeWeil.Money.payLt _ _ _ _ _ _ q895 q897 q571) :);
     have q899 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q831 q849) (HeckeWeil.Money.stepTT _ _ _ q883 q898) :); have q900 := (HeckeWeil.Money.stepLT _ _ _ q757 (HeckeWeil.Money.stepLT _ _ _ q825 q899) :);
     (HeckeWeil.Money.crash _ q900 :) :); (HeckeWeil.Money.refuteLe _ _ q901 :)
   have q907 := fun (q903 : 0 < q75) => have q906 := (fun (q904 : q74 ≤ 0) => have q905 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q74) q904 :); (HeckeWeil.Money.absurdLe _ _ q905 q903 :) :);
     (HeckeWeil.Money.refuteLe _ _ q906 :)
   have q908 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q74) 128 (HeckeWeil.Money.protectCut _ q907 q346)
   have q909 := HeckeWeil.Money.DB.rpQ _ 0 9 (HeckeWeil.Money.relax _ _ q346)
   have q910 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q915 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035245754 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q916 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q915
   have q917 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q916
   let q918 := q357 + q87
   have q919 := HeckeWeil.Money.payLeft _ _ _ q918 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q917)
   let q920 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1774592
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q97
   have q921 := HeckeWeil.Money.payScale 35491840 1 (q518 + q918 + q121) (q920 + q918 + q121) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q121 _ q919)
   have q922 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 35491840 _ _ q89 q90 (@HeckeWeil.Money.payLeaf 0 35491840 q90))
   have q923 := HeckeWeil.Money.payRight _ _ _ q920 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q922)
   have q924 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q921 (HeckeWeil.Money.payLeft _ _ _ q121 _ q923)
   have q928 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q83 + HeckeWeil.Money.scale 1 q84) _ (HeckeWeil.Money.payLeaf 0 1 q77)
   have q929 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q84) _ (HeckeWeil.Money.payLeaf 0 1 q83)
   have q930 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q77) _ q929
   have q932 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q83) _ (HeckeWeil.Money.payLeaf 1 1 q84)
   have q933 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q77) _ q932
   have q934 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q83 + HeckeWeil.Money.scale 1 q84) _ (HeckeWeil.Money.payLeaf 0 1 q77)
   have q938 := fun (q925 : q84 = q84) (q926 : 0 < q83) => have q931 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q928 q930) (@HeckeWeil.Money.payRight 1 _ _ _ q84 (@HeckeWeil.Money.payRight 1 _ _ _ q84
     (@HeckeWeil.Money.payLeaf 1 1 q84))) (HeckeWeil.Money.flipEq _ _ q925) :); have q937 := (fun (q927 : q84 < q77) => have q935 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q83 (@HeckeWeil.Money.payZero 1 _)
     (@HeckeWeil.Money.payRight 1 _ _ _ q83 (@HeckeWeil.Money.payLeft 1 _ _ _ q83 (HeckeWeil.Money.payLeaf 0 1 q83))) q926) (HeckeWeil.Money.payLt _ _ _ _ _ _ q933 q934 q927) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q931 q935) :) :); (HeckeWeil.Money.refuteLt _ _ q937 :)
   have q939 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q73 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q73 q73 _ _
     (HeckeWeil.Money.NormLemma.rr q73) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q73 99))
   have q940 := HeckeWeil.Money.Translate.r_le _ _ _ _ q939 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q941 := HeckeWeil.Money.Translate.yes _ _ q940 (@And.left _ _ (@P_bounds u))
   have q942 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q247) q941
   have q943 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q82) (HeckeWeil.Money.DB.evenPos _ 16000 q942)
   have q944 := HeckeWeil.Money.protectCut _ q938 (HeckeWeil.Money.NormLemma.rr q84) q943
   have q945 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q77) _ _ _ (HeckeWeil.Money.Bridge.right q84) q361 q944
   let q948 := HeckeWeil.Money.scale 2 q83
   let q950 := HeckeWeil.Money.scale 2 q77
   let q951 := HeckeWeil.Money.scale 0 q84
   have q952 := HeckeWeil.Money.payLeft _ _ _ (q948 + q951) _ (HeckeWeil.Money.payLeaf 2 2 q77)
   have q953 := HeckeWeil.Money.payLeft _ _ _ q951 _ (HeckeWeil.Money.payLeaf 2 2 q83)
   let q954 := HeckeWeil.Money.scale 4 q77
   have q955 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q952 (HeckeWeil.Money.payRight _ _ _ q954 _ q953)
   have q961 := fun (q946 : q84 = q84) (q947 : q948 < q84) => have q956 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q950 q84 (@HeckeWeil.Money.payRight 2 _ _ q948 q84 (@HeckeWeil.Money.payLeaf 0 2 q84))) q955
     (HeckeWeil.Money.weakenEq _ _ q946) :); have q957 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q83 (HeckeWeil.Money.payRight _ _ _ q954 _ q953)) (@HeckeWeil.Money.payRight 1 _ _ q954 q84
     (@HeckeWeil.Money.payRight 1 q951 _ q948 q84 (@HeckeWeil.Money.payLeaf 0 1 q84))) q947 :); have q960 := (fun (q949 : q950 < q84) => have q958 := (HeckeWeil.Money.stepTT _ _ _ q957 (@HeckeWeil.Money.payLt 0 _ _ _ q950 q84
     (@HeckeWeil.Money.payScale 1 2 _ _ q77 (@HeckeWeil.Money.payLeft 2 q950 q954 _ q77 (HeckeWeil.Money.payLeaf 2 2 q77))) (@HeckeWeil.Money.payRight 1 _ _ q950 q84 (@HeckeWeil.Money.payRight 1 _ _ q948 q84
     (HeckeWeil.Money.payLeaf 1 1 q84))) q949) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q956 q958) :) :); (HeckeWeil.Money.refuteLt _ _ q960 :)
   let q963 := Real.log q83
   let q964 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q963
   have q969 := fun (q962 : q964 < q100) (q965 : 0 < q84) => have q968 := (fun (q966 : q84 ≤ q948) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q84 q100 (HeckeWeil.Money.Bridge.right q84) _ q948 q964
     (@HeckeWeil.Money.Bridge.dyadic _ q83 q963 (@HeckeWeil.Money.Bridge.right q83) 1) q965 q966) q962 :); (HeckeWeil.Money.refuteLe _ _ q968 :)
   let q979 := Real.log (q73 ^ 100)
   let q980 := Real.log (ParamV.P u)
   let q991 := Real.log q82
   let q995 := HeckeWeil.Money.scale 19323595714526784952140699883249805244932030464000000 q93
   let q996 := HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229 (Real.log 1) + q995
   let q997 := HeckeWeil.Money.scale 3549184 q94
   have q998 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 35491840 35491840 q88)
   have q999 := HeckeWeil.Money.payRight _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q997 _ q998)
   let q1000 := HeckeWeil.Money.scale 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000019323595714526784952140699883249805244932030464000000 1 + HeckeWeil.Money.scale 56786944000000 q74
   let q1001 := HeckeWeil.Money.scale 567869440000 q980
   let q1002 := q1000 + (q1001 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475520000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q1003 := HeckeWeil.Money.scale 35491840 q90
   let q1004 := q1003 + HeckeWeil.Money.scale 35491840 q991
   let q1005 := q101 + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1006 := HeckeWeil.Money.scale 35491840 q963 + q1005
   let q1007 := q1004 + q1006
   let q1008 := HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 q116
   let q1009 := HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 q118
   let q1010 := q1009 + HeckeWeil.Money.scale 567869440000 q979
   let q1011 := q1008 + q1010
   let q1012 := q1011 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q1013 := q1007 + q1012
   have q1014 := HeckeWeil.Money.payLeft _ _ _ q1013 _ (HeckeWeil.Money.payRight _ _ _ q1002 _ q999)
   have q1015 := HeckeWeil.Money.payLeft _ _ _ q1012 _ (@HeckeWeil.Money.payLeft 35491840 q1004 _ q1006 q90 (@HeckeWeil.Money.payLeft 35491840 q1003 _ _ q90 (@HeckeWeil.Money.payLeaf 35491840 35491840 q90)))
   let q1016 := HeckeWeil.Money.scale 70983680 q88
   let q1017 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q1016
   let q1018 := q996 + (q997 + q1017)
   let q1019 := q1002 + q1018
   have q1021 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475520000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 567869440000 q980)
   have q1022 := HeckeWeil.Money.payLeft _ _ _ q1018 _ (HeckeWeil.Money.payRight _ _ _ q1000 _ q1021)
   let q1023 := HeckeWeil.Money.scale 70983680 q90 + HeckeWeil.Money.scale 35491840 q991
   let q1024 := q1023 + q1006 + q1012
   let q1025 := HeckeWeil.Money.scale 0 q980
   let q1026 := q1025 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475520000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1027 := q1000 + q1026 + q1018
   have q1028 := HeckeWeil.Money.payScale 35491840 16000 (q1027 + q1024) (q1019 + q1024) q980 (HeckeWeil.Money.payLeft _ _ _ q1024 _ q1022)
   have q1029 := HeckeWeil.Money.payLeft _ _ _ q1012 _ (@HeckeWeil.Money.payLeft 35491840 q1023 _ q1006 q991 (@HeckeWeil.Money.payRight 35491840 _ _ _ q991 (@HeckeWeil.Money.payLeaf 35491840 35491840 q991)))
   have q1031 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70983680 q90 + HeckeWeil.Money.scale 70983680 q991) _ (@HeckeWeil.Money.payLeft 35491840 _ _ q1005 q963 (@HeckeWeil.Money.payLeaf 0 35491840 q963))
   have q1032 := HeckeWeil.Money.payRight _ _ _ q1027 _ (HeckeWeil.Money.payLeft _ _ _ q1012 _ q1031)
   let q1033 := HeckeWeil.Money.scale 0 q963
   have q1034 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70983680 q90) _ (HeckeWeil.Money.payLeaf 35491840 35491840 q991)
   have q1035 := HeckeWeil.Money.payLeft _ _ _ (q1033 + q1005) _ q1034
   have q1036 := HeckeWeil.Money.payRight _ _ _ q1027 _ (HeckeWeil.Money.payLeft _ _ _ q1012 _ q1035)
   have q1038 := HeckeWeil.Money.payLeft _ _ _ q1018 _ (@HeckeWeil.Money.payLeft 56786944000000 _ q1000 q1026 q74 (@HeckeWeil.Money.payRight 56786944000000 q326 _ _ q74 (@HeckeWeil.Money.payLeaf 0 56786944000000 q74)))
   let q1039 := q1023 + (q1033 + q1005)
   let q1040 := q1039 + q1012
   let q1041 := HeckeWeil.Money.scale 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000019323595714526784952140699883249805244932030464000000 1 + q326
   let q1042 := q1041 + q1026 + q1018
   have q1043 := HeckeWeil.Money.payScale 567869440000 100 (q1042 + q1040) (q1027 + q1040) q74 (HeckeWeil.Money.payLeft _ _ _ q1040 _ q1038)
   have q1044 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 567869440000 q1010 _ q1008 q979 (@HeckeWeil.Money.payRight 567869440000 _ _ q1009 q979
     (@HeckeWeil.Money.payLeaf 567869440000 567869440000 q979)))
   have q1045 := HeckeWeil.Money.payRight _ _ _ q1042 _ (HeckeWeil.Money.payRight _ _ _ q1039 _ q1044)
   have q1047 := HeckeWeil.Money.payLeft _ _ _ q1018 _
     (@HeckeWeil.Money.payLeft 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q1041 q1026 _
     (@HeckeWeil.Money.payLeft 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q326 _
     (@HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030464000000 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q1048 := HeckeWeil.Money.scale 1135738880000 q979
   let q1049 := q1008 + (q1009 + q1048)
   let q1050 := q1039 + (q1049 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q1051 := HeckeWeil.Money.scale 19323595714526784952140699883249805244932030464000000 1 + q326
   let q1052 := q1051 + q1026
   let q1053 := q1052 + q1018
   let q1054 := q1053 + q1050
   have q1055 := HeckeWeil.Money.payScale 19323595714526784952140699883249805244932030460450816 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1054 (q1042 + q1050) 1
     (HeckeWeil.Money.payLeft _ _ _ q1050 _ q1047)
   have q1056 := HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030460450816 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q1057 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475520000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1056
   have q1058 := HeckeWeil.Money.payRight _ _ _ q1051 _ (HeckeWeil.Money.payRight _ _ _ q1025 _ q1057)
   have q1059 := HeckeWeil.Money.payLeft _ _ _ q1050 _ (HeckeWeil.Money.payLeft _ _ _ q1018 _ q1058)
   have q1060 := HeckeWeil.Money.payScale 19323595714526784952140699883249805244932030460450816 1 q1054 (q1051 + (q1025 + (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475520000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q1018 + q1050) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q1059
   have q1064 := HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030460450816 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q1065 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1064
   have q1066 := HeckeWeil.Money.payRight _ _ _ q1039 _ (HeckeWeil.Money.payRight _ _ _ q1049 _ q1065)
   have q1068 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229 19323595714526784952140699883249805244932030456901632
     (Real.log 1)
   have q1069 := HeckeWeil.Money.payLeft _ _ _ (q997 + q1017) _ (HeckeWeil.Money.payLeft _ _ _ q995 _ q1068)
   let q1070 := q1039 + (q1049 + (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q1071 := HeckeWeil.Money.payLeft _ _ _ q1070 _ (HeckeWeil.Money.payRight _ _ _ q1052 _ q1069)
   let q1073 := HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997573779275753261590005050762668085185776107651005828861 (Real.log 1) + q995
   have q1074 := HeckeWeil.Money.payRight _ _ _ q1073 _ (@HeckeWeil.Money.payRight 3549184 _ q1017 q997 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q1016 _ (@HeckeWeil.Money.payLeaf 0 3549184 _)))
   have q1075 := HeckeWeil.Money.payLeft _ _ _ q1070 _ (HeckeWeil.Money.payRight _ _ _ q1052 _ q1074)
   have q1076 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q1077 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1076
   have q1078 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1077
   have q1079 := HeckeWeil.Money.payRight _ _ _ q1039 _ (HeckeWeil.Money.payRight _ _ _ q1049 _ q1078)
   let q1080 := q997 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q1016)
   let q1081 := q1073 + q1080
   let q1082 := q1052 + q1081
   let q1083 := q1039 + (q1049 + (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q1084 := q1082 + q1083
   have q1085 := HeckeWeil.Money.payScale 3549184 2 (q1082 + q1070) q1084 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q1082 _ q1079)
   have q1086 := HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q1087 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q1086
   have q1088 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1087
   have q1089 := HeckeWeil.Money.payRight _ _ _ q1039 _ (HeckeWeil.Money.payRight _ _ _ q1049 _ q1088)
   have q1090 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1085 (HeckeWeil.Money.payRight _ _ _ q1082 _ q1089)
   have q1093 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475520000000000 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1094 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1093
   have q1095 := HeckeWeil.Money.payRight _ _ _ q1051 _ (HeckeWeil.Money.payRight _ _ _ q1025 _ q1094)
   have q1096 := HeckeWeil.Money.payLeft _ _ _ q1083 _ (HeckeWeil.Money.payLeft _ _ _ q1081 _ q1095)
   let q1097 := q1051 + (q1025 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475520007098368
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q1098 := HeckeWeil.Money.payScale 3549184 2 q1084 (q1097 + q1081 + q1083) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1096
   have q1099 := HeckeWeil.Money.payRight _ _ _ q1097 _ (@HeckeWeil.Money.payLeft 3549184 q1073 _ q1080 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q995 _
     (@HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997573779275753261590005050762668085185776107651005828861 3549184 _)))
   have q1100 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1098 (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1099)
   have q1102 := HeckeWeil.Money.payRight _ _ _ q1023 _ (@HeckeWeil.Money.payRight 19323595714526784952140699883249805244932030460450816 _ q1005 q1033 _
     (@HeckeWeil.Money.payRight 19323595714526784952140699883249805244932030460450816 _ _ q101 _
     (@HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413 19323595714526784952140699883249805244932030460450816 _)))
   let q1103 := q270 + q1048
   have q1104 := HeckeWeil.Money.payLeft _ _ _ (q1008 + q1103 + (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q1102
   let q1105 := HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997573779275753261590005050762668085185776107651009378045 (Real.log 1) + q995
   let q1106 := q1097 + (q1105 + q1080)
   have q1107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 19323595714526784952140699883249805244932030460450816 q1103 _ q1008 q118
     (@HeckeWeil.Money.payLeft 19323595714526784952140699883249805244932030460450816 q270 q1009 q1048 q118 (@HeckeWeil.Money.payLeaf 0 19323595714526784952140699883249805244932030460450816 q118)))
   have q1108 := HeckeWeil.Money.payRight _ _ _ q1106 _ (HeckeWeil.Money.payRight _ _ _ q1039 _ q1107)
   have q1109 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1106 _ q1104) q1108
   let q1110 := q1023 + (q1033 + (q101 + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q1111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 19323595714526784952140699883249805244932030460450816 q1008 _ q1103 q116
     (@HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030460450816 19323595714526784952140699883249805244932030460450816 q116))
   have q1112 := HeckeWeil.Money.payRight _ _ _ q1106 _ (HeckeWeil.Money.payRight _ _ _ q1110 _ q1111)
   have q1114 := HeckeWeil.Money.payRight _ _ _ q1097 _ (@HeckeWeil.Money.payRight 3549184 _ q1080 q1105 q94 (@HeckeWeil.Money.payLeft 3549184 q778 q997 _ q94 (@HeckeWeil.Money.payLeaf 0 3549184 q94)))
   let q1115 := HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 q116
   let q1116 := q1110 + (q1115 + q1103 + (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060920901632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q1117 := HeckeWeil.Money.payRight _ _ _ q1105 _ (@HeckeWeil.Money.payRight 3549184 _ q1017 q778 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q1016 _ (@HeckeWeil.Money.payLeaf 0 3549184 _)))
   have q1118 := HeckeWeil.Money.payLeft _ _ _ q1116 _ (HeckeWeil.Money.payRight _ _ _ q1097 _ q1117)
   have q1119 := HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030464000000 3549184 q93
   have q1120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997573779275753261590005050762668085185776107651009378045
     (Real.log 1)) _ q1119
   have q1121 := HeckeWeil.Money.payLeft _ _ _ (q778 + q1017) _ q1120
   have q1122 := HeckeWeil.Money.payLeft _ _ _ q1116 _ (HeckeWeil.Money.payRight _ _ _ q1097 _ q1121)
   let q1126 := HeckeWeil.Money.scale 19323595714526784952140699883249805244932030467549184 q93
   let q1127 := HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997573779275753261590005050762668085185776107651009378045 (Real.log 1) + q1126
   have q1128 := HeckeWeil.Money.payRight _ _ _ q1127 _ (@HeckeWeil.Money.payRight 35491840 _ q1017 q778 q88 q998)
   have q1129 := HeckeWeil.Money.payLeft _ _ _ q1116 _ (HeckeWeil.Money.payRight _ _ _ q1097 _ q1128)
   let q1130 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 35491840 q88
   let q1131 := q1097 + (q1127 + (q778 + q1130)) + q1116
   have q1132 := HeckeWeil.Money.payScale 3549184 10 q1131 (q1097 + (q1127 + (q778 + q1017)) + q1116) q88 q1129
   have q1133 := HeckeWeil.Money.payRight _ _ _ q1097 _ (@HeckeWeil.Money.payRight 3549184 _ _ q1127 q94 (@HeckeWeil.Money.payLeft 3549184 q778 q997 q1130 q94 (@HeckeWeil.Money.payLeaf 0 3549184 q94)))
   let q1134 := q997 + q1130
   let q1135 := q1127 + q1134
   let q1136 := q1097 + q1135 + q1116
   have q1137 := HeckeWeil.Money.payScale 3549184 1 q1131 q1136 q94 (HeckeWeil.Money.payLeft _ _ _ q1116 _ q1133)
   have q1139 := HeckeWeil.Money.payLeaf 7098368 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475520000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1139
   have q1141 := HeckeWeil.Money.payRight _ _ _ q1051 _ (HeckeWeil.Money.payRight _ _ _ q1025 _ q1140)
   have q1142 := HeckeWeil.Money.payLeft _ _ _ q1116 _ (HeckeWeil.Money.payLeft _ _ _ q1135 _ q1141)
   let q1143 := q1025 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1144 := q1051 + q1143 + q1135 + q1116
   have q1145 := HeckeWeil.Money.payScale 27875931498163278926919647840810451882475519994880000000000000000000000000000000000000000000000000002787593149816327892691964784081045188247552000000 10000 q1144 q1136 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1142
   have q1146 := HeckeWeil.Money.payLeft _ _ _ q1135 _
     (@HeckeWeil.Money.payLeft 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000019323595714526784952140699883249805244932030464000000 q1051 _ q1143 _
     (@HeckeWeil.Money.payLeft 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000019323595714526784952140699883249805244932030464000000 _ _ q326 _
     (@HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030464000000 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000019323595714526784952140699883249805244932030464000000 _)))
   let q1147 := HeckeWeil.Money.scale 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000038647191429053569904281399766499610489864060928000000 1 + q326
   let q1148 := q1147 + q1143 + q1135
   have q1149 := HeckeWeil.Money.payScale 27875931498163278926919647840810451882475519994880000000000000000000000000000000000000000000000000002787593149816327892691964784081045188247552000000 6932 q1144 (q1148 + q1116) 1
     (HeckeWeil.Money.payLeft _ _ _ q1116 _ q1146)
   have q1151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1064
   have q1152 := HeckeWeil.Money.payRight _ _ _ (q1115 + q1103) _ q1151
   have q1153 := HeckeWeil.Money.payRight _ _ _ q1148 _ (HeckeWeil.Money.payRight _ _ _ q1110 _ q1152)
   have q1154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 19323595714526784952140699883249805244932030460450816 q1103 _ q1115 q118
     (@HeckeWeil.Money.payLeft 19323595714526784952140699883249805244932030460450816 q270 q1009 q1048 q118 (@HeckeWeil.Money.payLeaf 0 19323595714526784952140699883249805244932030460450816 q118)))
   have q1155 := HeckeWeil.Money.payRight _ _ _ q1148 _ (HeckeWeil.Money.payRight _ _ _ q1110 _ q1154)
   have q1157 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 567869440000 q1010 _ q1115 q979 (@HeckeWeil.Money.payRight 567869440000 _ q1048 q1009 q979
     (@HeckeWeil.Money.payLeaf 567869440000 567869440000 q979)))
   have q1158 := HeckeWeil.Money.payRight _ _ _ q1148 _ (HeckeWeil.Money.payRight _ _ _ q1110 _ q1157)
   let q1159 := q1115 + q1010 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q1160 := HeckeWeil.Money.payLeft _ _ _ (q1110 + q1159) _ (@HeckeWeil.Money.payLeft 567869440000 _ _ q1135 q980 (@HeckeWeil.Money.payRight 567869440000 q1143 _ q1147 q980 (@HeckeWeil.Money.payLeft 567869440000 q1025 q1001 _ q980
     (HeckeWeil.Money.payLeaf 0 567869440000 q980))))
   have q1162 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 35491840 q100)
   have q1163 := HeckeWeil.Money.payRight _ _ _ q1023 _ (HeckeWeil.Money.payRight _ _ _ q1033 _ q1162)
   let q1164 := q1147 + (q1001 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q1135
   have q1165 := HeckeWeil.Money.payRight _ _ _ q1164 _ (HeckeWeil.Money.payLeft _ _ _ q1159 _ q1163)
   have q1166 := HeckeWeil.Money.payLeaf 7098368 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1166
   have q1168 := HeckeWeil.Money.payRight _ _ _ q1147 _ (HeckeWeil.Money.payRight _ _ _ q1001 _ q1167)
   let q1169 := q1023 + (q1033 + (HeckeWeil.Money.scale 0 q100 + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + q1159
   have q1170 := HeckeWeil.Money.payLeft _ _ _ q1169 _ (HeckeWeil.Money.payLeft _ _ _ q1135 _ q1168)
   let q1171 := q1147 + (q1001 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42590208 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q1172 := q1171 + q1135
   have q1173 := HeckeWeil.Money.payScale 35491840 1 (q1164 + q1169) (q1172 + q1169) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1170
   have q1174 := HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 0 q100 + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 35491840 q963)
   have q1175 := HeckeWeil.Money.payLeft _ _ _ q1159 _ (HeckeWeil.Money.payRight _ _ _ q1023 _ q1174)
   have q1176 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1173 (HeckeWeil.Money.payRight _ _ _ q1172 _ q1175)
   have q1180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 q991) _ (HeckeWeil.Money.payLeaf 35491840 35491840 q90)
   have q1181 := HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 35491840 q963 + (HeckeWeil.Money.scale 0 q100 + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ q1180
   have q1182 := HeckeWeil.Money.payRight _ _ _ q1172 _ (HeckeWeil.Money.payLeft _ _ _ q1159 _ q1181)
   have q1183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 q963) _ q1162
   have q1184 := HeckeWeil.Money.payLeft _ _ _ q1159 _ (HeckeWeil.Money.payRight _ _ _ q1004 _ q1183)
   have q1186 := HeckeWeil.Money.payLeaf 0 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 q963) _ (HeckeWeil.Money.payRight _ _ _ q101 _ q1186)
   have q1188 := HeckeWeil.Money.payLeft _ _ _ q1159 _ (HeckeWeil.Money.payRight _ _ _ q1004 _ q1187)
   have q1189 := HeckeWeil.Money.payRight _ _ _ q1171 _
     (@HeckeWeil.Money.payLeft 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413 q1127 _ q1134 _
     (@HeckeWeil.Money.payLeft 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413 _ _ q1126 _
     (@HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997573779275753261590005050762668085185776107651009378045 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997535132084324208020100769362901585575286243590088476413 _)))
   let q1190 := q1004 + (HeckeWeil.Money.scale 35491840 q963 + (q101 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q1191 := HeckeWeil.Money.payLeft _ _ _ (q1190 + q1159) _ q1189
   have q1193 := HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030460450816 19323595714526784952140699883249805244932030460450816 q116
   have q1194 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q1010 _ q1193)
   have q1195 := HeckeWeil.Money.payRight _ _ _ (q1171 + (HeckeWeil.Money.scale 557518629963265578538392956816209037649510399897599999999999999999999999999999999999999999999999995108911360077469610105820125569670761062351241097854458
     (Real.log 1) + q1126 + q1134)) _ (HeckeWeil.Money.payRight _ _ _ q1190 _ q1194)
   have q1196 := HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030467549184 19323595714526784952140699883249805244932030460450816 q93
   have q1197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 557518629963265578538392956816209037649510399897599999999999999999999999999999999999999999999999995108911360077469610105820125569670761062351241097854458
     (Real.log 1)) _ q1196
   have q1198 := HeckeWeil.Money.payRight _ _ _ q1171 _ (HeckeWeil.Money.payLeft _ _ _ q1134 _ q1197)
   let q1199 := q1011 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q1200 := q1190 + q1199
   have q1203 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229
     (Real.log 1)
   have q1204 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38647191429053569904281399766499610489864060928000000 q93) _ q1203
   have q1205 := HeckeWeil.Money.payRight _ _ _ q1171 _ (HeckeWeil.Money.payLeft _ _ _ q1134 _ q1204)
   have q1206 := HeckeWeil.Money.payLeaf 42590208 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1206
   have q1208 := HeckeWeil.Money.payRight _ _ _ q1147 _ (HeckeWeil.Money.payRight _ _ _ q1001 _ q1207)
   let q1209 := HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229
     (Real.log 1) + HeckeWeil.Money.scale 38647191429053569904281399766499610489864060928000000 q93 + q1134
   have q1210 := HeckeWeil.Money.payLeft _ _ _ q1200 _ (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1208)
   let q1211 := q1147 + (q1001 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620591517437
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q1209
   have q1212 := HeckeWeil.Money.payScale 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229 1 (q1171 + q1209 + q1200) (q1211 + q1200)
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1210
   have q1213 := HeckeWeil.Money.payLeaf 0 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620548927229 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35491840 q963) _ (HeckeWeil.Money.payRight _ _ _ q101 _ q1213)
   have q1215 := HeckeWeil.Money.payLeft _ _ _ q1199 _ (HeckeWeil.Money.payRight _ _ _ q1004 _ q1214)
   have q1216 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1212 (HeckeWeil.Money.payRight _ _ _ q1211 _ q1215)
   let q1218 := q1001 + (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475519983517437
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1219 := q1041 + q1218
   have q1220 := HeckeWeil.Money.payRight _ _ _ q1219 _ (@HeckeWeil.Money.payLeft 19323595714526784952140699883249805244932030464000000 q996 _ q1134 q93
     (@HeckeWeil.Money.payRight 19323595714526784952140699883249805244932030464000000 q995 _ _ q93 (@HeckeWeil.Money.payLeaf 19323595714526784952140699883249805244932030464000000 19323595714526784952140699883249805244932030464000000 q93)))
   let q1221 := q1007 + q1199
   have q1222 := HeckeWeil.Money.payLeaf 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000019323595714526784952140699883249805244932030464000000 19323595714526784952140699883249805244932030464000000 1
   have q1223 := HeckeWeil.Money.payLeft _ _ _ q1218 _ (HeckeWeil.Money.payLeft _ _ _ q326 _ q1222)
   have q1224 := HeckeWeil.Money.payLeft _ _ _ q1221 _ (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1223)
   have q1225 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1221 _ q1220) q1224
   have q1226 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199948799999999999999999999999999999999999999999999999997554455680038734805052910062784835380531175620591517437 2473420251459428473874009585055975071351299899392000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1226
   have q1228 := HeckeWeil.Money.payRight _ _ _ q1147 _ (HeckeWeil.Money.payRight _ _ _ q1001 _ q1227)
   have q1229 := HeckeWeil.Money.payLeft _ _ _ q1221 _ (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1228)
   let q1230 := q1211 + q1221
   have q1231 := HeckeWeil.Money.payScale 19323595714526784952140699883249805244932030464000000 128 q1230 (q1147 + q1218 + q1209 + q1221) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1229
   have q1232 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1225 (HeckeWeil.Money.payNeg _ _ _ _ q1231)
   let q1233 := q996 + q1134
   have q1234 := HeckeWeil.Money.payScale 56786944000000 340282366920938463463374607431768211456 (q1219 + q1233 + q1221) q1230 q546 q1232
   have q1235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 193235957145267849521406998832498052449320304604508160000000000000000000000000000000000000000000000019323595714526784952140699883249805244932030464000000 1) _
     (HeckeWeil.Money.payLeaf 0 56786944000000 q74)
   have q1236 := HeckeWeil.Money.payLeft _ _ _ q1233 _ (HeckeWeil.Money.payLeft _ _ _ q1218 _ q1235)
   have q1238 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1077
   have q1239 := HeckeWeil.Money.payRight _ _ _ q1007 _ (HeckeWeil.Money.payRight _ _ _ q1011 _ q1238)
   let q1240 := q1000 + q1218 + q1233
   let q1241 := q1240 + q1013
   have q1242 := HeckeWeil.Money.payScale 1733 4096 q1241 (q1240 + q1221) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q1240 _ q1239)
   have q1243 := HeckeWeil.Money.payLeaf 278759314981632789269196478408104518824755199948800000000000000000000000000000000000000000000000000027875931498163278926919647840810451882475519983517437 16482563 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19323595714526784952140699883249805244932030460450816
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1243
   have q1245 := HeckeWeil.Money.payRight _ _ _ q1000 _ (HeckeWeil.Money.payRight _ _ _ q1001 _ q1244)
   have q1246 := HeckeWeil.Money.payLeft _ _ _ q1013 _ (HeckeWeil.Money.payLeft _ _ _ q1233 _ q1245)
   have q1247 := HeckeWeil.Money.payScale 1733 9511 q1241 (q1002 + q1233 + q1013) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1246
   have q1253 := fun (q970 : q547 ≤ q74) (q971 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q972 : q116 ≤ q93) (q973 : Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q974 : q90 < q100) (q975 : q554 = q555) (q976 : q94 = q557) (q977 : q116 = q559) (q978 : q979 ≤ q980) (q981 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q118) (q982 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q983 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q984 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q985 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q986 : Real.log 1 = 0) (q987 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q988 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q989 : q979 = q320) (q990 : q963 = -q991) (q992 : q991 = HeckeWeil.Money.scale 16000 q980) (q993 : q90 = q577) => have q1020 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q1014)
     (HeckeWeil.Money.payRight _ _ _ q1019 _ q1015) (HeckeWeil.Money.flipEq _ _ q993) :); have q1030 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1028 (HeckeWeil.Money.payRight _ _ _ q1027 _ q1029) (HeckeWeil.Money.flipEq _ _ q992) :);
     have q1037 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1032 (HeckeWeil.Money.payNeg _ _ _ _ q1036) (HeckeWeil.Money.weakenEq _ _ q990) :); have q1046 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1043 q1045 (HeckeWeil.Money.flipEq _ _ q989) :);
     have q1061 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1055 q1060 (@HeckeWeil.Money.flipEq _ _ q988) :); have q1062 := (HeckeWeil.Money.stepLL _ _ _ q1037 (HeckeWeil.Money.stepLL _ _ _ q1046 q1061) :);
     have q1063 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1020 q1030) q1062 :); have q1067 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1059 (HeckeWeil.Money.payRight _ _ _ q1053 _ q1066)
     (@HeckeWeil.Money.flipEq _ _ q987) :); have q1072 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 19323595714526784952140699883249805244932030456901632 _) q1071 (HeckeWeil.Money.flipEq _ _ q986) :);
     have q1091 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1075 q1090 (@HeckeWeil.Money.weakenEq _ _ q984) :); have q1092 := (HeckeWeil.Money.stepLL _ _ _ q1067 (HeckeWeil.Money.stepLL _ _ _ q1072 q1091) :);
     have q1101 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1082 _ q1089) q1100 (@HeckeWeil.Money.weakenEq _ _ q983) :); have q1113 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1109 q1112
     (HeckeWeil.Money.flipEq _ _ q977) :); have q1123 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1116 _ q1114) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1118 q1122) (HeckeWeil.Money.weakenEq _ _ q976) :);
     have q1124 := (HeckeWeil.Money.stepLL _ _ _ q1101 (HeckeWeil.Money.stepLL _ _ _ q1113 q1123) :); have q1125 := (HeckeWeil.Money.stepLL _ _ _ q1063 (HeckeWeil.Money.stepLL _ _ _ q1092 q1124) :);
     have q1138 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1132 q1137 (HeckeWeil.Money.weakenEq _ _ q975) :); have q1150 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1145 q1149 q985 :);
     have q1156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1153 q1155 q981 :); have q1161 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1158 q1160 q978 :); have q1185 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1182
     (HeckeWeil.Money.payRight _ _ _ q1172 _ q1184) q974 :); have q1192 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1172 _ q1188) q1191 q973 :); have q1201 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1195
     (HeckeWeil.Money.payLeft _ _ _ q1200 _ q1198) q972 :); have q1202 := (HeckeWeil.Money.stepTT _ _ _ q1185 (HeckeWeil.Money.stepTL _ _ _ q1192 q1201) :); have q1217 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q1200 _ q1205) q1216 q971 :); have q1237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1234 (HeckeWeil.Money.payLeft _ _ _ q1221 _ q1236) q970 :);
     have q1248 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1242 q1247 q982 :); have q1249 := (HeckeWeil.Money.stepTL _ _ _ q1217 (HeckeWeil.Money.stepLL _ _ _ q1237 q1248) :); have q1252 := (fun (q994 : q100 ≤ q964) =>
     have q1177 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1165 q1176 q994 :); have q1178 := (HeckeWeil.Money.stepLL _ _ _ q1156 (HeckeWeil.Money.stepLL _ _ _ q1161 q1177) :); have q1179 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q1138 q1150) q1178 :); have q1250 := (HeckeWeil.Money.stepTT _ _ _ q1179 (HeckeWeil.Money.stepTT _ _ _ q1202 q1249) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1125 q1250) :) :);
     (HeckeWeil.Money.refuteLe _ _ q1252 :)
   have q1260 := fun (q1254 : q84 = q84) (q1255 : 0 < q83) => have q1259 := (fun (q1256 : q84 ≤ q77) => have q1257 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q83 (@HeckeWeil.Money.payZero 1 _)
     (@HeckeWeil.Money.payRight 1 _ _ _ q83 (@HeckeWeil.Money.payLeft 1 _ _ _ q83 (HeckeWeil.Money.payLeaf 0 1 q83))) q1255) (@HeckeWeil.Money.payLe 1 _ _ _ q84 q77 q933 q934 q1256) :); have q1258 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q84 q84 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q928 q930) (@HeckeWeil.Money.payRight 1 _ _ _ q84 (@HeckeWeil.Money.payRight 1 _ _ _ q84 (HeckeWeil.Money.payLeaf 1 1 q84)))
     (@HeckeWeil.Money.flipEq q84 q84 q1254)) q1257 :); (HeckeWeil.Money.crash _ q1258 :) :); (HeckeWeil.Money.refuteLe _ _ q1259 :)
   have q1261 := HeckeWeil.Money.protectCut _ q1260 (HeckeWeil.Money.NormLemma.rr q84) q943
   have q1262 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q77) _ _ _ (HeckeWeil.Money.Bridge.right q84) q361 q1261
   have q1263 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q247) q941
   have q1264 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
   have q1265 := HeckeWeil.Money.protectCut _ q1253 q908 q508 q483 q462 q1262 q909 (HeckeWeil.Money.DB.mulLogP _ _ q346) q297 q1263 (@HeckeWeil.Money.DB.logPosLe _ q114 (@Real.exp_pos _) q295) q1264
     (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl) HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) q910 (HeckeWeil.Money.DB.powLog q73 100) (Real.log_inv q82)
     (HeckeWeil.Money.DB.powLog (ParamV.P u) 16000) (Real.log_inv q76)
   have q1266 := HeckeWeil.Money.protectCut _ q961 (HeckeWeil.Money.NormLemma.rr q84) (HeckeWeil.Money.protectCut _ q969 q1265 q945)
   have q1267 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q84) _ q950 _ (@HeckeWeil.Money.Bridge.dyadic _ q77 q90 (@HeckeWeil.Money.Bridge.right q77) 1) q945 q1266
   have q1268 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 35491840 q121 q141 _ q100 q132) q924 q1267
   have q1269 := HeckeWeil.Money.payLeaf 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070737594 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1269
   have q1271 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1270
   let q1272 := HeckeWeil.Money.scale 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q89 + q1003) + q87
   have q1273 := HeckeWeil.Money.payLeft _ _ _ q1272 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q1271)
   let q1274 := q148 + q1272 + q121
   have q1275 := HeckeWeil.Money.payScale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q1274 (q920 + q1272 + q121) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q121 _ q1273)
   have q1276 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1275 (@HeckeWeil.Money.payScale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q1274 _ _
     (@HeckeWeil.Money.payLeft 17745920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q121 _
     (@HeckeWeil.Money.payLeft 17745920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q148 q98 q1272 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q146)))) HeckeWeil.Money.LogConst.upper
   have q1280 := fun (q72 : (@Not (@LE.le ℝ _ (q3 * 0.1 * ((Arch.fogV u + q18) ^ 2 + 1 / X u * 16)) (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))) :)) => have q438 := (HeckeWeil.Money.Translate.no _ _
     (HeckeWeil.Money.Translate.r_le _ _ _ _ q432 q437) q72 :); have q439 := (HeckeWeil.Money.DB.logPosLt _ _ q362 (HeckeWeil.Money.refuteLe _ _ q438) :); have q440 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 17745920 _ q371 _ q78 (@HeckeWeil.Money.payRight 17745920 _ q368 q370 q78 q358)) (HeckeWeil.Money.payRight _ _ _ q389 _ q387) q439 :); have q441 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q378 q379) (HeckeWeil.Money.stepLT _ _ _ q384 q440) :); have q442 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q348 q364) q441 :);
     have q911 := (HeckeWeil.Money.protectCut _ q902 q908 q508 q483 q462 q439 (HeckeWeil.Money.DB.mulLogP _ _ q362) q909 (HeckeWeil.Money.DB.mulLogP _ _ q346) q297 q264 (HeckeWeil.Money.DB.mulLogP _ _ q251)
     (HeckeWeil.Money.DB.mulLogP _ _ q249) (@HeckeWeil.Money.DB.logPosLe _ q114 (@Real.exp_pos _) q295) q379 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl)
     (HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl) (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) (HeckeWeil.Money.LogConst.ratLog 0 9) HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) q910 (Real.log_inv q73)
     (Real.log_inv q76) :); have q912 := (HeckeWeil.Money.protectCut _ q536 (HeckeWeil.Money.NormLemma.rr q104) (HeckeWeil.Money.protectCut _ q544 q911 q250) :); have q913 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right q104) _ q526 _ (@HeckeWeil.Money.Bridge.dyadic _ q85 q86 (@HeckeWeil.Money.Bridge.right q85) 1) q250 q912 :); have q914 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q513
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q519 q521) q913 :); have q1277 := (HeckeWeil.Money.stepLT _ _ _ q914 (HeckeWeil.Money.stepLT _ _ _ q1268 q1276) :); have q1278 := (HeckeWeil.Money.stepTT _ _ _ q442
     (HeckeWeil.Money.stepTT _ _ _ q511 q1277) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q300 q1278) :)
   have q1281 := Eq.mpr (id q71) (Classical.byContradiction q1280)
   have q1282 := Eq.mpr (id q66) (Eq.mpr (id q68) (Eq.mpr (id q70) q1281))
   have q1283 := LE.le.trans q60 (Eq.mpr (id q62) (Eq.mpr (id q63) q1282))
   have q1284 := Eq.mpr (id q22) (Eq.mpr (id q24) (Eq.mpr (id q26) (id q1283)))
   exact Eq.mpr (id q4) (LE.le.trans q16 (Eq.mpr (id q20) q1284)))

variable {c} {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {y z : F c.S.tape.Cut}

private lemma ends
    (p : Arch.SeedV c.S.tape c.S.raw J w c.l y) (hm : c.S.tape.Calibrated c.S.raw)
    (Y : c.Flag) (h : c.S.Exposes c.slot (clip y (-C0) C0) Y) :
    c.AtEnds w J Y := by
  intro s b G I hI hb k
  rw [(transported_unwarp c h hb).dist_sq_eq (c.transported_route h G)]
  refine sum_rare c hI (fun σ hσ => ?_) (fun σ => ?_)
  · rcases k σ hσ with ⟨_,a,e⟩ | ⟨eb,f,e⟩
    · exact pow_le_pow_left₀ dist_nonneg (p.endpoint hm a e) _
    · rw [eb, e, p.endpoint_dummy hm, dist_self, zero_pow (by decide)]
      exact sq_nonneg _
  · rw [warp_clip, unwarp_clip, show (16:ℝ) = (2+2)^2 by norm_num]
    refine pow_le_pow_left₀ dist_nonneg ((dist_clip_le ..).trans ((dist_triangle _ 0 _).trans ?_)) _
    rw [dist_comm 0, ← size, ← size, size_unwarp, size_warp]
    exact add_le_add p.size_Y p.size_Y

private lemma paths {N : ℕ} [NeZero N] (fine : u.P ^ (100*A) ≤ N)
    (p : Arch.PreparedV c.S.tape c.S.raw J w c.l N y z)
    (X : c.Flag) (h : c.S.Exposes c.slot p.padOffset X) :
    c.AtPaths w J X := by
  intro s b b' k
  have hb (σ) : Eligible d.n c.l.safe (b σ) := by
    obtain ⟨f,h₀,_,a,_⟩ := (k σ).via
    rw [← h₀]
    exact (a 0).1
  rw [(transported_unwarp c h hb).gap_eq
    (transported_unwarp c h fun σ => (k σ).finalEligible)]
  exact (c.slot_sum_le (fun σ => p.path fine (k σ))).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2 _
                                                                let q2 := scale c.q
                                                                let q3 := ParamV.P u ^ (2 * A)
                                                                have q4 := HeckeWeil.Money.payScale 1 10 (HeckeWeil.Money.scale 10 ((ParamV.P u ^ 4000)⁻¹ * q2) + HeckeWeil.Money.scale 0
                                                                  (HeckeWeil.Money.NormLemma.qp 0 9 * ((ParamV.P u ^ 4000)⁻¹ * q2)) :) (HeckeWeil.Money.scale 10 ((ParamV.P u ^ 4000)⁻¹ * q2) + HeckeWeil.Money.scale 10
                                                                  (HeckeWeil.Money.NormLemma.qp 0 9 * ((ParamV.P u ^ 4000)⁻¹ * q2)) :) (HeckeWeil.Money.NormLemma.qp 0 9 * ((ParamV.P u ^ 4000)⁻¹ * q2) :) (@HeckeWeil.Money.payRight 10 _ _ _ _
                                                                  (@HeckeWeil.Money.payLeaf 0 10 _))
                                                                have q5 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 10 ((ParamV.P u ^ 4000)⁻¹ * q2) + HeckeWeil.Money.scale 0
                                                                  (HeckeWeil.Money.NormLemma.qp 0 9 * ((ParamV.P u ^ 4000)⁻¹ * q2)) :) (HeckeWeil.Money.scale 11 ((ParamV.P u ^ 4000)⁻¹ * q2) + HeckeWeil.Money.scale 0
                                                                  (HeckeWeil.Money.NormLemma.qp 0 9 * ((ParamV.P u ^ 4000)⁻¹ * q2)) :) ((ParamV.P u ^ 4000)⁻¹ * q2 :) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 10 1 _))
                                                                have q6 := HeckeWeil.Money.DB.mulScale 0 9 ((ParamV.P u ^ 4000)⁻¹ * q2 :)
                                                                have q7 := HeckeWeil.Money.payLe _ _ _ _ _ _ q4 q5 (HeckeWeil.Money.weakenEq _ _ q6)
                                                                have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                have q9 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
                                                                have q10 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                                have q11 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                                have q12 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                                have q13 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q11 q12
                                                                have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q10 q13)
                                                                have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q14) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                have q16 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q15
                                                                have q17 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ q9 (HeckeWeil.Money.NormLemma.tr _ _ _ q16 q17)
                                                                have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q18
                                                                have q20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q19
                                                                have q21 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                have q22 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (2 * A)
                                                                have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                                have q24 := HeckeWeil.Money.NormLemma.qp_mul 1 0 1999 0 3999 0 rfl
                                                                have q25 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q23 q24)
                                                                have q26 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q25
                                                                have q27 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 3999
                                                                have q28 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (HeckeWeil.Money.NormLemma.tr _ _ _ q26 q27)
                                                                have q29 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q28)
                                                                have q30 := HeckeWeil.Money.NormLemma.ti1' ((ParamV.P u ^ 4000)⁻¹ :)
                                                                have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 q3) (HeckeWeil.Money.NormLemma.tr _ _ _ q29 q30)
                                                                have q32 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q20 q21) q31
                                                                have q33 := HeckeWeil.Money.NormLemma.tr _ _ _ q32 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q2 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                  (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q2 _)))
                                                                have q34 := HeckeWeil.Money.Translate.r_le _ _ _ _ q33 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv q2 q3) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                  (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q28)) (@HeckeWeil.Money.NormLemma.ticomm q2 _)))
                                                                have q37 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (ParamV.P u ^ 4000 :)) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 2000)
                                                                have q38 := HeckeWeil.Money.DB.mulNN _ _ q37 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
                                                                have q39 := HeckeWeil.Money.payZero 9 (HeckeWeil.Money.scale 1 ((ParamV.P u ^ 4000)⁻¹ * q2) + HeckeWeil.Money.scale 10
                                                                  (HeckeWeil.Money.NormLemma.qp 0 9 * ((ParamV.P u ^ 4000)⁻¹ * q2)) :)
                                                                have q40 := HeckeWeil.Money.payLeaf 1 9 ((ParamV.P u ^ 4000)⁻¹ * q2 :)
                                                                have q41 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10 (HeckeWeil.Money.NormLemma.qp 0 9 * ((ParamV.P u ^ 4000)⁻¹ * q2)) :) _ q40
                                                                have q44 := fun (q1 : ¬q2 * 0.1 * (1 / q3) ≤ q2 / q3) => have q35 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q34 q1) :);
                                                                  have q36 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 10 _)) (@HeckeWeil.Money.payRight 10 _ _ _ _
                                                                  (@HeckeWeil.Money.payLeaf 0 10 _)) q35 :); have q42 := (HeckeWeil.Money.stepTL _ _ _ q36 (HeckeWeil.Money.payLe _ _ _ _ _ _ q39 q41 q38) :);
                                                                  (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q7 q42) :)
                                                                exact Classical.byContradiction q44))

end Activation.SceneV

open Activation.SceneV

/-- Slot primer theorem from archimedean preparation. -/
instance primerTheoryV [PriceTheory] [ArchTheoryV] : PrimerTheoryV where
  primer c w J N _ fine T low := by
    have cal := c.S.calibrated T.tensor
    obtain ⟨_,_,p⟩ := ArchTheoryV.prepare c.S.tape c.S.raw J w c.l N cal fine
    exact mount p T low (ends p.toSeedV cal) (paths fine p)

end OAI.NumberTheory.ShaFiniteness
