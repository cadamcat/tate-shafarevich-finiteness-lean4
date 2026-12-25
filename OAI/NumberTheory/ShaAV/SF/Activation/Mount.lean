-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Display
public import OAI.NumberTheory.ShaAV.SF.Activation.Pad
import OAI.NumberTheory.ShaFiniteness.FS.Exact
public import OAI.NumberTheory.ShaFiniteness.Activation.Mount

/- Modified from ShaFiniteness.Activation.Mount; see also credits in ShaFiniteness. -/

/-!
# Transferring the prepared flags; paying for the floored flag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable [TapeTheory] [FlagTheory.{1}]

namespace Activation.SceneV

variable {u : ParamV} {d : ActDataV u} {c : SceneV d}

lemma balance_view {x} (hx : c.S.Fine x) :
    c.critical.balance (c.S.view c.slot x) ≤ c.critical.mass + c.S.tape.ht x := by
  have h := c.S.valid_nil.price hx c.slot
  rw [c.S.tape.deg_nil, mul_neg] at h
  change -((actSlot c.q).nu * _) ≤ c.critical.price _ at h
  rw [WC.Bundle.balance, sub_eq_add_neg]
  exact add_le_add le_rfl ((neg_le.mp h).trans
    (mul_le_of_le_one_left hx.small.ht_nonneg ((actSlot_nu_bounds c.q).2.trans (by norm_num))))

lemma tally_balance {x : F c.S.tape.Cut} {X : c.Flag}
    (h : c.S.Exposes c.slot x X)
    (k : Simple x) (b : InCap (-C0) C0 x) (hx : ∀ r, c.S.Fine (cut x r)) :
    tally c.critical.balance X (-C0) C0 ≤ (C0 - -C0) * c.critical.mass +
      spread c.S.tape.ht x := by
  rw [k.spread_eq c.S.tape.ht_bot b, c.S.tape.ht_top, mul_zero, zero_add,
    ← tally_const x _ (by (set_option backward.isDefEq.respectTransparency false in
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
                           exact Classical.byContradiction q16))]
  unfold tally
  rw [← integral_add (k.integrableOn fun _ => c.critical.mass) (k.integrableOn _)]
  refine integral_mono ((h.simple k).integrableOn _)
    (k.integrableOn fun x => c.critical.mass + c.S.tape.ht x) ?_
  intro r
  dsimp only
  rw [h.shows]
  exact balance_view (hx r)

lemma exposes_offset (c : SceneV d) (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N] :
    c.S.Exposes c.slot (w.offset c.S.tape N) (c.offset w N) := by
  refine FS.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [WorkshopV.offset, Tape.cut_offset, ← Obj.Hom.map_top]
    exact c.S.good_top.map (Op.rat_blocks ..)
  · rw [c.cut_offset, WorkshopV.offset, Tape.cut_offset, ← Obj.Hom.map_top,
      ← Obj.Hom.map_top, c.S.tie.view_map _ c.S.good_top (Op.rat_blocks ..), c.S.view_top]

lemma mount [PriceTheory] {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {N : ℕ} [NeZero N] {y z : F c.S.tape.Cut}
    (p : Arch.PreparedV c.S.tape c.S.raw J w c.l N y z)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    (ends : ∀ Y, c.S.Exposes c.slot (clip y (-C0) C0) Y → c.AtEnds w J Y)
    (path : ∀ X, c.S.Exposes c.slot p.padOffset X → c.AtPaths w J X) :
    ∃ Y Z, c.Primer w J N Y Z := by
  obtain ⟨Y,h⟩ := FS.exists_exposes c.slot (fun r => (p.recipe_Y r).fine.good)
  obtain ⟨I,dI,g⟩ := p.recipe_padded
  obtain ⟨Z,k⟩ := FS.exists_exposes c.slot (fun r => (g r).fine.good)
  refine ⟨Y,Z, pulse p.toSeedV h T, correlation p.toSeedV h T, ends _ (h.clip ..), ?_,
    k.simple p.simple_padded, k.cap (by (set_option backward.isDefEq.respectTransparency false in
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
                                         exact Classical.byContradiction q16)) p.cap_padded, ?_, ?_, ⟨I,dI,?_⟩, ?_,
    path _ (k.cadd (c.exposes_offset w N))⟩
  · rw [k.dist_sq_eq (h.clip ..)]
    exact (c.slot_sum_le (fun _ => pow_le_pow_left₀ dist_nonneg p.close_padded 2)).trans
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1 qi2 _ _
           let q2 := scale c.q
           let q4 := Real.log (Nat.cast (Param.r u.base))
           let q6 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
           have q11 := fun (q7 : q6 ≤ 0) => have q10 := (fun (q8 : 0 < q4) => have q9 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q4) q8 :); (HeckeWeil.Money.absurdLt _ _ q9 q7 :) :);
             (HeckeWeil.Money.refuteLt _ _ q10 :)
           have q14 := fun (q3 : 0 < q4) => have q13 := (fun (q5 : q6 ≤ 0) => HeckeWeil.Money.badPair _ _ q3 (HeckeWeil.Money.protectCut _ q11 q5) :); (HeckeWeil.Money.refuteLe _ _ q13 :)
           have q15 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q21 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
           have q25 := fun (q16 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q17 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q19 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
             (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q16 :);
             have q20 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
             (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q17 :); have q24 := (fun (q18 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
             have q22 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q21 q18 :);
             have q23 := (HeckeWeil.Money.stepTT _ _ _ q19 (HeckeWeil.Money.stepTT _ _ _ q20 q22) :); (HeckeWeil.Money.crash _ q23 :) :); (HeckeWeil.Money.refuteLt _ _ q24 :)
           have q26 := HeckeWeil.Money.protectCut _ q25 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
           have q27 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q15 2) HeckeWeil.Money.DB.onePos q26
           have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
           have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
           have q30 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q29
           have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ q30 (@HeckeWeil.Money.NormLemma.ti1' _)
           have q32 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q31
           let q33 : ℝ := Nat.cast u.base.t
           have q34 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q32) (HeckeWeil.Money.NormLemma.rr q33)
           have q35 := HeckeWeil.Money.Translate.yes _ _ q34 (Param.t_big u.base)
           have q36 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q35
           let q38 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q33)
           let q39 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q33
           have q42 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q38) _ (HeckeWeil.Money.payLeaf 0 1 q39)
           have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q42
           have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q39) _ (HeckeWeil.Money.payLeaf 1 1 q38)
           have q45 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q44
           have q50 := fun (q37 : q38 = q39) (q40 : q38 ≤ q4) => have q46 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q45 (HeckeWeil.Money.flipEq _ _ q37) :); have q49 := (fun (q41 : q4 < q39) => have q47 := (HeckeWeil.Money.stepLT _ _ _
             (@HeckeWeil.Money.payLe 1 _ _ _ q38 q4 q45 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q40) (@HeckeWeil.Money.payLt 0 _ _ _ q4 q39 (@HeckeWeil.Money.payLeft 1 _ _ _ q4
             (@HeckeWeil.Money.payLeaf 1 1 q4)) q43 q41) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q46 q47) :) :); (HeckeWeil.Money.refuteLt _ _ q49 :)
           have q51 := HeckeWeil.Money.NormLemma.ticomm q33 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q52 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
           have q53 := HeckeWeil.Money.DB.rpPos _ q33 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
           have q54 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
           have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q33 q33
             (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q33)))
           have q56 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q54 q55) (Param.r_eq u.base)
           have q57 := HeckeWeil.Money.DB.logPosLe _ _ q53 (HeckeWeil.Money.flipEq _ _ q56)
           have q58 := HeckeWeil.Money.protectCut _ q50 (HeckeWeil.Money.DB.rpLog _ _ _ q51 q52) q57
           have q59 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q4) (HeckeWeil.Money.DB.mulPP _ _ q27 q36) q58
           have q60 := HeckeWeil.Money.DB.Same.pos (@HeckeWeil.Money.DB.invSame _) (HeckeWeil.Money.protectCut _ q14 q59)
           let q62 := HeckeWeil.Money.scale 1 q6
           let q63 := HeckeWeil.Money.scale 100 q4
           let q65 := q6⁻¹
           let q66 := q6 ^ HeckeWeil.Money.NormLemma.qp 0 9
           let q67 := q66⁻¹
           let q68 := q65 + q67
           let q69 := HeckeWeil.Money.scale 2 q68
           let q71 := Real.log q65
           let q72 := Real.log q68
           let q73 := q67 * q2
           let q74 := Real.log q73
           let q75 := q68 ^ 2
           let q76 := q75 * q2
           let q77 := HeckeWeil.Money.NormLemma.qp 0 9 * q76
           let q78 := Real.log q77
           let q79 := Real.log q67
           let q80 := Real.log q2
           let q81 := Real.log q66
           let q82 := Real.log q6
           let q83 := Real.log q76
           let q84 := Real.log q75
           let q85 := q84 + q80
           let q86 := Real.log (HeckeWeil.Money.NormLemma.qp 0 9) + q83
           let q87 := HeckeWeil.Money.scale 2 q72
           let q88 := -q82
           let q89 := -q81
           let q90 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q79
           let q92 := HeckeWeil.Money.scale 2 q67
           let q93 := HeckeWeil.Money.scale 2 q65
           let q102 := Real.log q33
           let q121 := HeckeWeil.Money.scale 2560000 q74
           let q122 := q121 + (HeckeWeil.Money.scale 2560000 q80 + HeckeWeil.Money.scale 5120000 q71)
           have q123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 q79) _ (HeckeWeil.Money.payLeaf 2560000 2560000 q81)
           have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q123
           let q125 := HeckeWeil.Money.scale 4864000 (Real.log q4)
           let q126 := HeckeWeil.Money.scale 5120000 q82
           let q127 := HeckeWeil.Money.scale 9728000 (Real.log 1) + (q125 + q126)
           let q128 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q127
           have q129 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q124)
           let q130 := HeckeWeil.Money.scale 2560000 q84
           let q131 := HeckeWeil.Money.scale 2560000 q83
           let q132 := HeckeWeil.Money.scale 5120000 q72 + q131
           let q133 := HeckeWeil.Money.scale 2560000 q78
           let q134 := q133 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
           let q135 := Real.log q39
           let q136 := HeckeWeil.Money.scale 4864000 q135
           let q137 := HeckeWeil.Money.scale 4864000 q102 + HeckeWeil.Money.scale 4864000 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           let q138 := q136 + q137 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q139 := q130 + q132 + q134 + q138
           have q140 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q129)
           have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000 q81) _ (HeckeWeil.Money.payLeaf 2560000 2560000 q79)
           have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q141
           have q143 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q142)
           let q145 := HeckeWeil.Money.scale 5120000 q79
           let q146 := HeckeWeil.Money.scale 5120000 q81 + q145
           let q147 := HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q146
           have q148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 q80) _ (HeckeWeil.Money.payLeaf 0 5120000 q71)
           have q149 := HeckeWeil.Money.payRight _ _ _ q147 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q148)
           have q150 := HeckeWeil.Money.payLeft _ _ _ q139 _ (HeckeWeil.Money.payRight _ _ _ q128 _ q149)
           have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9728000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 5120000 _ q126 q125 q82 (@HeckeWeil.Money.payLeaf 0 5120000 q82))
           have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q151
           let q153 := HeckeWeil.Money.scale 0 q71
           let q154 := HeckeWeil.Money.scale 2560000 q80 + q153
           let q155 := q121 + q154
           let q156 := q147 + q155
           have q157 := HeckeWeil.Money.payLeft _ _ _ q139 _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q152)
           have q159 := HeckeWeil.Money.payLeft _ _ _ q138 _ (@HeckeWeil.Money.payLeft 2560000 _ _ q134 q84 (@HeckeWeil.Money.payLeft 2560000 _ q130 q132 q84 (@HeckeWeil.Money.payLeaf 0 2560000 q84)))
           let q160 := HeckeWeil.Money.scale 0 q82
           let q161 := q125 + q160
           let q162 := HeckeWeil.Money.scale 9728000 (Real.log 1) + q161
           let q163 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162 + q156
           let q164 := HeckeWeil.Money.scale 0 q84
           have q165 := HeckeWeil.Money.payRight _ _ _ q164 _ (@HeckeWeil.Money.payLeft 5120000 _ _ q131 q72 (@HeckeWeil.Money.payLeaf 5120000 5120000 q72))
           have q166 := HeckeWeil.Money.payLeft _ _ _ q138 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q165)
           let q167 := HeckeWeil.Money.scale 10240000 q72 + q131
           let q168 := q164 + q167
           let q169 := q168 + q134
           let q170 := q169 + q138
           let q171 := q163 + q170
           have q172 := HeckeWeil.Money.payScale 2560000 2 (q163 + (q164 + q132 + q134 + q138)) q171 q72 (HeckeWeil.Money.payRight _ _ _ q163 _ q166)
           have q175 := HeckeWeil.Money.payLeaf 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
           have q176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q175
           have q177 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q176)
           let q178 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162 + q156
           let q179 := q178 + q170
           have q180 := HeckeWeil.Money.payScale 4864000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q179 q171 1 (HeckeWeil.Money.payLeft _ _ _ q170 _ q177)
           have q181 := HeckeWeil.Money.payLeaf 4864000 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
           have q182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q181
           have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q182
           have q184 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q183)
           have q185 := HeckeWeil.Money.payScale 4864000 1 q179 (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 9728000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162 + q156 + q170) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (HeckeWeil.Money.payLeft _ _ _ q170 _ q184)
           have q187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4864000 q137 _ q136 _ (@HeckeWeil.Money.payRight 4864000 _ _ _ _
             (@HeckeWeil.Money.payLeaf 4864000 4864000 _)))
           have q188 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q169 _ q187)
           have q190 := HeckeWeil.Money.payLeaf 9728000 7168000 (Real.log 1)
           have q191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q190)
           let q192 := q136 + (HeckeWeil.Money.scale 4864000 q102 + HeckeWeil.Money.scale 9728000 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
           let q193 := q192 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q194 := HeckeWeil.Money.payLeft _ _ _ (q169 + q193) _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q191)
           have q197 := HeckeWeil.Money.payLeaf 0 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
           have q198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q197
           have q199 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q198)
           have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 16896000 (Real.log 1) + q161) + q156) _ (HeckeWeil.Money.payLeft _ _ _ q193 _ q199)
           have q201 := HeckeWeil.Money.payLeaf 16896000 2560000 (Real.log 1)
           have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q201)
           let q203 := q168 + (q133 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q204 := HeckeWeil.Money.payLeft _ _ _ (q203 + q193) _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q202)
           have q205 := HeckeWeil.Money.payLeaf 0 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
           have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q205
           have q207 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q206)
           let q208 := HeckeWeil.Money.scale 19456000 (Real.log 1) + q161
           have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q208 + q156) _ q207
           have q210 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q204 (HeckeWeil.Money.payNeg _ _ _ _ q209)
           have q212 := HeckeWeil.Money.payLeaf 9728000 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
           have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q212
           have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q213
           have q215 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q214)
           let q216 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180036328000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q208
           let q217 := q216 + q156
           let q218 := q203 + (q192 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)))))
           have q219 := HeckeWeil.Money.payScale 2560000 1 (q217 + (q203 + (q192 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 9728000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q217 + q218) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q217 _ q215)
           have q220 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180036328000 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q220
           have q222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q221
           have q223 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q222)
           have q224 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 (HeckeWeil.Money.payLeft _ _ _ q218 _ q223)
           have q225 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q205
           have q226 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q225)
           have q228 := HeckeWeil.Money.payLeaf 0 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
           have q229 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q228
           have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q229
           have q231 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q230)
           let q232 := q203 + (q192 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)))))
           have q233 := HeckeWeil.Money.payScale 4864000 2 (q217 + q232) (q217 + (q203 + (q192 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 9728000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q217 _ q231)
           have q234 := HeckeWeil.Money.payLeaf 0 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
           have q235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q234
           have q236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q235
           have q237 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q236)
           have q238 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q233 (HeckeWeil.Money.payRight _ _ _ q217 _ q237)
           have q239 := HeckeWeil.Money.payRight _ _ _ q216 _ (@HeckeWeil.Money.payLeft 4864000 q147 _ q155 _ (@HeckeWeil.Money.payLeft 4864000 _ _ q146 _ (@HeckeWeil.Money.payLeaf 4864000 4864000 _)))
           let q242 := HeckeWeil.Money.scale 14592000 (Real.log 1) + q161
           have q243 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q243
           have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q244
           let q246 := HeckeWeil.Money.scale 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q146
           let q247 := q246 + q155
           have q248 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q245)
           let q249 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q242
           let q250 := q249 + q247
           have q251 := HeckeWeil.Money.payScale 4864000 2 (q250 + q232)
             (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180036328000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q242 + q247 + q232) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q232 _ q248)
           have q252 := HeckeWeil.Money.payLeaf 14592000 4864000 (Real.log 1)
           have q253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180036328000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q252)
           have q254 := HeckeWeil.Money.payLeft _ _ _ q232 _ (HeckeWeil.Money.payLeft _ _ _ q247 _ q253)
           have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q234
           have q256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q255
           have q257 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q256)
           let q259 := q192 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q260 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
             (HeckeWeil.Money.payLeaf 0 2560000 q78)
           have q261 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q260)
           let q262 := HeckeWeil.Money.scale 0 q78
           have q263 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q262 _ q198)
           have q264 := HeckeWeil.Money.payRight _ _ _ q250 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q263)
           let q265 := q262 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
           have q266 := HeckeWeil.Money.payLeft _ _ _ q265 _ (@HeckeWeil.Money.payRight 2560000 q167 _ q164 q83 (@HeckeWeil.Money.payRight 2560000 q131 _ _ q83 (@HeckeWeil.Money.payLeaf 2560000 2560000 q83)))
           have q267 := HeckeWeil.Money.payRight _ _ _ q250 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q266)
           have q269 := HeckeWeil.Money.payLeft _ _ _ q259 _ (@HeckeWeil.Money.payLeft 2560000 q168 _ q265 q84 (@HeckeWeil.Money.payLeft 2560000 q164 q130 q167 q84 (@HeckeWeil.Money.payLeaf 0 2560000 q84)))
           have q270 := HeckeWeil.Money.payRight _ _ _ q246 _ (@HeckeWeil.Money.payRight 2560000 q154 _ q121 q80 (@HeckeWeil.Money.payLeft 2560000 _ _ q153 q80 (@HeckeWeil.Money.payLeaf 2560000 2560000 q80)))
           let q271 := q130 + q167
           let q272 := q271 + q265
           let q273 := q272 + q259
           have q274 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payRight _ _ _ q249 _ q270)
           have q275 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q250 _ q269) q274
           let q279 := HeckeWeil.Money.scale 0 (Real.log q4)
           have q280 := HeckeWeil.Money.payLeaf 4864000 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           let q281 := q121 + (HeckeWeil.Money.scale 5120000 q80 + q153)
           have q282 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q280)
           have q283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 14592000 (Real.log 1) + (q279 + q160))) _ q282
           have q284 := HeckeWeil.Money.payLeft _ _ _ q160 _ (HeckeWeil.Money.payLeaf 0 4864000 (Real.log q4))
           have q285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14592000 (Real.log 1)) _ q284
           have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q285
           have q287 := HeckeWeil.Money.payLeft _ _ _ (q246 + q281) _ q286
           have q288 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q273 _ q283) (HeckeWeil.Money.payLeft _ _ _ q273 _ q287)
           have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14592000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 4864000 q160 _ q279 q82 (@HeckeWeil.Money.payLeaf 0 4864000 q82))
           have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q289
           let q291 := q147 + q281
           have q292 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q290)
           have q297 := fun (q293 : 0 < q65) => have q296 := (fun (q294 : q6 ≤ 0) => have q295 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q6) q294 :); (HeckeWeil.Money.absurdLe _ _ q295 q293 :) :);
             (HeckeWeil.Money.refuteLe _ _ q296 :)
           let q300 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 14592000 (Real.log 1) + (q279 + HeckeWeil.Money.scale 4864000 q82))
           have q301 := HeckeWeil.Money.payRight _ _ _ q300 _ (@HeckeWeil.Money.payLeft 2560000 _ q147 q281 q81 (@HeckeWeil.Money.payRight 2560000 _ q146 _ q81 (@HeckeWeil.Money.payLeft 2560000 _ _ q145 q81
             (HeckeWeil.Money.payLeaf 2560000 2560000 q81))))
           let q302 := HeckeWeil.Money.scale 2560000 q81
           let q303 := HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q302 + q145)
           let q304 := q303 + q281
           let q305 := q300 + q304 + q273
           have q306 := HeckeWeil.Money.payScale 256000 10 q305 (q300 + q291 + q273) q81 (HeckeWeil.Money.payLeft _ _ _ q273 _ q301)
           have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14592000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 256000 _ q126 q279 q82 (@HeckeWeil.Money.payLeaf 4864000 256000 q82))
           have q308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q307
           have q309 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payLeft _ _ _ q304 _ q308)
           let q310 := HeckeWeil.Money.scale 14592000 (Real.log 1) + (q279 + q126)
           let q311 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310
           have q312 := HeckeWeil.Money.payScale 256000 1 q305 (q311 + q304 + q273) q82 q309
           have q314 := HeckeWeil.Money.payRight _ _ _ q311 _ (@HeckeWeil.Money.payLeft 2560000 _ q303 q155 q79 (@HeckeWeil.Money.payRight 2560000 _ _ _ q79 (@HeckeWeil.Money.payRight 2560000 _ q145 q302 q79
             (HeckeWeil.Money.payLeaf 2560000 2560000 q79))))
           have q315 := HeckeWeil.Money.payRight _ _ _ q303 _ (@HeckeWeil.Money.payRight 2560000 q154 _ q121 q80 (@HeckeWeil.Money.payLeft 2560000 _ _ q153 q80 (@HeckeWeil.Money.payLeaf 2560000 2560000 q80)))
           have q316 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payRight _ _ _ q311 _ q315)
           have q317 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q273 _ q314) q316
           let q318 := HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q302 + HeckeWeil.Money.scale 2560000 q79)
           have q319 := HeckeWeil.Money.payRight _ _ _ q318 _ (@HeckeWeil.Money.payLeft 2560000 q121 _ q154 q74 (@HeckeWeil.Money.payLeaf 2560000 2560000 q74))
           have q320 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payRight _ _ _ q311 _ q319)
           have q326 := HeckeWeil.Money.payLeaf 0 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q326
           have q328 := HeckeWeil.Money.payRight _ _ _ q271 _ (HeckeWeil.Money.payRight _ _ _ q262 _ q327)
           let q329 := HeckeWeil.Money.scale 0 q102 + HeckeWeil.Money.scale 9728000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           have q330 := HeckeWeil.Money.payLeft _ _ _ (q136 + q329 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q328
           let q331 := q318 + (HeckeWeil.Money.scale 5120000 q74 + q154)
           let q332 := q311 + q331
           have q333 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000
             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4864000 q329 _ q136 q102 (@HeckeWeil.Money.payLeft 4864000 _ _ _ q102 (@HeckeWeil.Money.payLeaf 0 4864000 q102)))
           have q334 := HeckeWeil.Money.payRight _ _ _ q332 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q333)
           have q335 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q332 _ q330) q334
           let q336 := q271 + (q262 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000
             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 4864000 q136 _ q329 q135 (@HeckeWeil.Money.payLeaf 4864000 4864000 q135))
           have q338 := HeckeWeil.Money.payRight _ _ _ q332 _ (HeckeWeil.Money.payRight _ _ _ q336 _ q337)
           have q341 := HeckeWeil.Money.payLeaf 0 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1
           have q342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q341
           have q343 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q342)
           let q344 := HeckeWeil.Money.scale 9728000 q135
           let q345 := q344 + q329
           let q346 := q336 + (q345 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)))))
           let q347 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310 + q331 + q346
           have q348 := HeckeWeil.Money.payScale 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018002404 6931 q347 (q332 + q346) 1 (HeckeWeil.Money.payLeft _ _ _ q346 _ q343)
           have q349 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q349
           have q351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q350
           have q352 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q351)
           let q353 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 972800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360050640000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310 + q331 + q346
           have q354 := HeckeWeil.Money.payScale 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018002404 10000 q347 q353 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             (HeckeWeil.Money.payLeft _ _ _ q346 _ q352)
           have q355 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180052570000 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179998070000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q355
           have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q356
           have q358 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q357)
           let q359 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180052570000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310 + q331 + q346
           have q360 := HeckeWeil.Money.payScale 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017999807 10000 q359 q353 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             (HeckeWeil.Money.payLeft _ _ _ q346 _ q358)
           have q361 := HeckeWeil.Money.payLeaf 0 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1
           have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180052570000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q361
           have q363 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q362)
           let q364 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180052570000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310 + q331 + q346
           have q365 := HeckeWeil.Money.payScale 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017999807 6932 q359 q364 1 (HeckeWeil.Money.payLeft _ _ _ q346 _ q363)
           have q368 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000 28530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q369 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q368
           have q370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q369
           have q371 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q370)
           let q372 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310
           let q373 := q372 + q331
           let q374 := q373 + q346
           have q375 := HeckeWeil.Money.payScale 3000 9510 q374 q364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q346 _ q371)
           have q376 := HeckeWeil.Money.payLeaf 0 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
           have q377 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q376
           have q378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q377
           have q379 := HeckeWeil.Money.payRight _ _ _ q336 _ (HeckeWeil.Money.payRight _ _ _ q345 _ q378)
           have q380 := HeckeWeil.Money.payScale 3000 4096 q374 (q373 + (q336 + (q345 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q373 _ q379)
           have q381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4864000 _ q329 q344 _ (@HeckeWeil.Money.payRight 4864000 _ _ _ _
             (@HeckeWeil.Money.payLeaf 4864000 4864000 _)))
           have q382 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q336 _ q381)
           have q383 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4864000 _ q137 q344 q102 (@HeckeWeil.Money.payLeft 4864000 _ _ _ q102
             (@HeckeWeil.Money.payLeaf 0 4864000 q102)))
           have q384 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q336 _ q383)
           let q385 := q318 + q155
           let q386 := q372 + q385
           let q387 := q344 + q137 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
             (HeckeWeil.Money.payLeaf 0 2560000 q78)
           have q389 := HeckeWeil.Money.payLeft _ _ _ q387 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q388)
           let q394 := q271 + (q133 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q395 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payLeaf 4864000 4864000 q135)
           have q396 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q395
           have q397 := HeckeWeil.Money.payRight _ _ _ q386 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q396)
           have q398 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payLeaf 0 4864000 (Real.log q4))
           have q399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14592000 (Real.log 1)) _ q398
           have q400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q399
           let q401 := q394 + q138
           have q402 := HeckeWeil.Money.payLeft _ _ _ q401 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q400)
           have q404 := HeckeWeil.Money.payLeaf 9728000 4864000 (Real.log 1)
           have q405 := HeckeWeil.Money.payLeft _ _ _ (q125 + q126) _ q404
           have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q405
           have q407 := HeckeWeil.Money.payLeft _ _ _ q401 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q406)
           have q408 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q409 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q408
           have q410 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q409
           have q411 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q410)
           let q412 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180033768000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q127 + q385
           have q413 := HeckeWeil.Money.payScale 4864000 2 (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q127 + q385 + q401) (q412 + q401) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q401 _ q411)
           have q414 := HeckeWeil.Money.payRight _ _ _ q412 _ (@HeckeWeil.Money.payLeft 4864000 q394 _ q138 _ (@HeckeWeil.Money.payRight 4864000 _ q134 q271 _ (@HeckeWeil.Money.payRight 4864000 _ _ q133 _ q327)))
           have q416 := HeckeWeil.Money.payRight _ _ _ q130 _ (@HeckeWeil.Money.payLeft 5120000 _ _ q131 q72 (@HeckeWeil.Money.payLeaf 5120000 5120000 q72))
           have q417 := HeckeWeil.Money.payLeft _ _ _ q138 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q416)
           have q418 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180033768000 5120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q419 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q418
           have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q419
           have q421 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q420)
           have q422 := HeckeWeil.Money.payScale 5120000 1 (q412 + q139) (q128 + q385 + q139) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q139 _ q421)
           have q423 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q422 (@HeckeWeil.Money.payLeft 5120000 _ _ q139 q71 (@HeckeWeil.Money.payRight 5120000 q385 _ q128 q71 (@HeckeWeil.Money.payRight 5120000 q155 q122 q318 q71
             (HeckeWeil.Money.payRight _ _ _ q121 _ q148))))
           have q429 := fun (q424 : q90 < q72) (q425 : 0 < q68) => have q428 := (fun (q426 : q68 ≤ q92) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q68 q72 (HeckeWeil.Money.Bridge.right q68) _ q92 q90
             (@HeckeWeil.Money.Bridge.dyadic _ q67 q79 (@HeckeWeil.Money.Bridge.right q67) 1) q425 q426) q424 :); (HeckeWeil.Money.refuteLe _ _ q428 :)
           have q440 := fun (q61 : q62 = q63 → q38 = q39 → 0 < q6 → q4 ≤ q38 → 0 < q39) (q64 : q68 = q68 → 0 < q65 → 0 < q67 → q65 ≤ q69) (q70 : q71 ≤ HeckeWeil.Money.scale 1 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + q72 → q74 < q78 → q74 = q79 + q80 → HeckeWeil.Money.scale 10 q81 = HeckeWeil.Money.scale 1 q82 → q83 = q85 → q78 = q86 → HeckeWeil.Money.scale 9510 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0) → HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → q84 = q87 → q71 = q88 → q79 = q89 → q90 < q72) (q91 : q68 = q68 → q92 < q68 → q68 ≤ q93) (q94 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q95 : q39 ≤ q4) (q96 : 0 < q68) (q97 : q83 = q85) (q98 : q78 = q86) (q99 : q4 ≤ q38) (q100 : q38 = q39) (q101 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q102) (q103 : HeckeWeil.Money.scale 9510 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q104 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q105 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
             (q106 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q107 : Real.log
             (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (q108 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
             (q109 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q110 : Real.log 1 = 0) (q111 : 0 < q2) (q112 : q73 < q77) (q113 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (q114 : HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
             (q115 : q84 = q87) (q116 : q68 = q68) (q117 : q71 = q88) (q118 : q79 = q89) (q119 : q62 = q63) => have q144 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q140 (HeckeWeil.Money.payLeft _ _ _ q139 _ q143)
             (HeckeWeil.Money.flipEq _ _ q118) :); have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q150 (HeckeWeil.Money.payNeg _ _ _ _ q157) (HeckeWeil.Money.weakenEq _ _ q117) :); have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (HeckeWeil.Money.payRight _ _ _ q163 _ q159) q172 (HeckeWeil.Money.weakenEq _ _ q115) :); have q174 := (HeckeWeil.Money.stepLL _ _ _ q144 (HeckeWeil.Money.stepLL _ _ _ q158 q173) :);
             have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q180 q185 (@HeckeWeil.Money.flipEq _ _ q114) :); have q189 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q170 _ q184) q188
             (@HeckeWeil.Money.flipEq _ _ q113) :); have q195 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 7168000 _) q194 (HeckeWeil.Money.flipEq _ _ q110) :); have q196 := (HeckeWeil.Money.stepLL _ _ _ q186
             (HeckeWeil.Money.stepLL _ _ _ q189 q195) :); have q211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q200 q210 (@HeckeWeil.Money.weakenEq _ _ q107) :); have q227 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q224
             (HeckeWeil.Money.payRight _ _ _ q217 _ q226) (@HeckeWeil.Money.flipEq _ _ q106) :); have q240 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q238 (HeckeWeil.Money.payLeft _ _ _ q232 _ q239) (@HeckeWeil.Money.flipEq _ _ q105) :);
             have q241 := (HeckeWeil.Money.stepLL _ _ _ q211 (HeckeWeil.Money.stepLL _ _ _ q227 q240) :); have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 q254)
             (HeckeWeil.Money.payRight _ _ _ q250 _ q257) (@HeckeWeil.Money.flipEq _ _ q104) :); have q268 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q250 _ q261) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q264 q267)
             (HeckeWeil.Money.weakenEq _ _ q98) :); have q276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q267 q275 (HeckeWeil.Money.weakenEq _ _ q97) :); have q277 := (HeckeWeil.Money.stepLL _ _ _ q258
             (HeckeWeil.Money.stepLL _ _ _ q268 q276) :); have q278 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q174 q196) (HeckeWeil.Money.stepLL _ _ _ q241 q277) :); have q366 := (HeckeWeil.Money.stepTT _ _ _
             (HeckeWeil.Money.payLt _ _ _ _ _ _ q348 q354 q109) (HeckeWeil.Money.payLt _ _ _ _ _ _ q360 q365 q108) :); have q415 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q407 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q413 q414) q94 :);
             have q439 := (fun (q120 : 0 < q65) => have q298 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q297 q120) :); have q299 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q288 q292 (HeckeWeil.Money.flipEq _ _ q298) :);
             have q313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q306 q312 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q6 0 9 (@HeckeWeil.Money.relax _ q6 (HeckeWeil.Money.protectCut _ q297 q120)))) :);
             have q321 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.protectCut _ q297 q120) :); have q322 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q66) q321 :);
             have q323 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q322 q111) :); have q324 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q317 q320 (HeckeWeil.Money.flipEq _ _ q323) :);
             have q325 := (HeckeWeil.Money.stepLL _ _ _ q299 (HeckeWeil.Money.stepLL _ _ _ q313 q324) :); have q339 := (q61 q119 q100 (HeckeWeil.Money.protectCut _ q297 q120) q99 :); have q340 := (HeckeWeil.Money.flipEq _ _
             (HeckeWeil.Money.DB.mulLogP _ _ q339) :); have q367 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q335 q338 q340) q366 :); have q390 := (HeckeWeil.Money.DB.logPosLt _ _
             (HeckeWeil.Money.DB.mulPP _ _ q322 q111) q112 :); have q391 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2560000 _ q373 _ q74 (@HeckeWeil.Money.payRight 2560000 _ q331 q372 q74 q319))
             (HeckeWeil.Money.payRight _ _ _ q386 _ q389) q390 :); have q392 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q382 q384 q101) q391 :); have q393 := (HeckeWeil.Money.stepLT _ _ _
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q375 q380 q103) q392 :); have q403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q397 q402 (@HeckeWeil.Money.Bridge.cmpLe _ q39 q135 (@HeckeWeil.Money.Bridge.right q39) _ q4 _
             (HeckeWeil.Money.Bridge.right q4) q339 q95) :); have q430 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q65) _ q69 _ (@HeckeWeil.Money.Bridge.dyadic _ q68 q72 (HeckeWeil.Money.Bridge.right q68) 1) q120
             (q64 q116 q120 q322) :); have q431 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q297 q120) :); have q432 := (q70 q430 q390 q323
             (HeckeWeil.Money.DB.rpQ _ 0 9 q431) q97 q98 q103 q106 q107 q108 q109 q110 q115 q117 q118 :); have q433 := (q91 q116 (HeckeWeil.Money.protectCut _ q429 q432 q96) :); have q434 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
             (HeckeWeil.Money.Bridge.right q68) _ q93 _ (@HeckeWeil.Money.Bridge.dyadic _ q65 q71 (@HeckeWeil.Money.Bridge.right q65) 1) q96 q433 :); have q435 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (HeckeWeil.Money.payRight _ _ _ q412 _ q417) q423 q434 :); have q436 := (HeckeWeil.Money.stepLL _ _ _ q403 (HeckeWeil.Money.stepLL _ _ _ q415 q435) :); have q437 := (HeckeWeil.Money.stepTT _ _ _
             (HeckeWeil.Money.stepLT _ _ _ q325 q367) (HeckeWeil.Money.stepTL _ _ _ q393 q436) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q278 q437) :) :); (HeckeWeil.Money.refuteLt _ _ q439 :)
           let q446 := HeckeWeil.Money.scale 0 q6
           let q447 := HeckeWeil.Money.scale 100 q39 + HeckeWeil.Money.scale 100 q38
           let q448 := q63 + q446 + q447
           have q449 := HeckeWeil.Money.payScale 1 1 q448 (q63 + q62 + q447) q6 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payRight 1 _ q62 q63 q6 (@HeckeWeil.Money.payLeaf 0 1 q6)))
           have q450 := HeckeWeil.Money.payScale 1 100 q448 (HeckeWeil.Money.scale 200 q4 + q446 + q447) q4 (@HeckeWeil.Money.payLeft 100 _ _ q447 q4 (@HeckeWeil.Money.payLeft 100 q63 _ q446 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
           have q452 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q39) _ (HeckeWeil.Money.payLeaf 0 100 q38)
           have q453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4 + q446) _ q452
           have q454 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q38) _ (HeckeWeil.Money.payLeaf 100 100 q39)
           have q455 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4 + q446) _ q454
           have q457 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q4 + q446 + (HeckeWeil.Money.scale 200 q39 + HeckeWeil.Money.scale 0 q38))
           have q458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4) _ (HeckeWeil.Money.payLeaf 0 1 q6)
           have q459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q39 + HeckeWeil.Money.scale 0 q38) _ q458
           have q465 := fun (q441 : q62 = q63) (q442 : q38 = q39) (q443 : 0 < q6) (q444 : q4 ≤ q38) => have q451 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q449 q450 (HeckeWeil.Money.weakenEq _ _ q441) :);
             have q456 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q453 q455 (HeckeWeil.Money.weakenEq _ _ q442) :); have q460 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 q63 _ q62 q4
             (@HeckeWeil.Money.payLeaf 100 100 q4))) (@HeckeWeil.Money.payRight 100 _ q447 _ q38 q452) q444 :); have q464 := (fun (q445 : q39 ≤ 0) => have q461 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q39 _
             (@HeckeWeil.Money.payRight 100 _ _ _ q39 q454) (@HeckeWeil.Money.payZero 100 _) q445) q460 :); have q462 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q457 q459 q443) q461 :);
             have q463 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q451 q456) q462 :); (HeckeWeil.Money.crash _ q463 :) :); (HeckeWeil.Money.refuteLe _ _ q464 :)
           have q470 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q93 _ q65 (@HeckeWeil.Money.payLeaf 0 2 q65)) (@HeckeWeil.Money.payRight 2 _ _ q93 q67 (@HeckeWeil.Money.payLeft 2 _ q92 q69 q67
             (@HeckeWeil.Money.payLeaf 0 2 q67)))
           let q473 := HeckeWeil.Money.scale 1 q65
           have q474 := HeckeWeil.Money.payZero 2 (q473 + (HeckeWeil.Money.scale 0 q67 + HeckeWeil.Money.scale 4 q68))
           have q475 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q68) _ (HeckeWeil.Money.payLeaf 0 2 q67)
           have q477 := HeckeWeil.Money.payScale 1 2 (q473 + (q92 + q69)) (q473 + (q92 + HeckeWeil.Money.scale 4 q68)) q68 (@HeckeWeil.Money.payRight 2 _ _ q473 q68 (@HeckeWeil.Money.payRight 2 q69 _ q92 q68
             (@HeckeWeil.Money.payLeaf 2 2 q68)))
           have q481 := fun (q466 : q68 = q68) (q467 : 0 < q65) (q468 : 0 < q67) => have q471 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q470 (@HeckeWeil.Money.payRight 2 _ _ _ q68 (@HeckeWeil.Money.payRight 2 q69 _ _ q68
             (@HeckeWeil.Money.payLeaf 2 2 q68))) (HeckeWeil.Money.flipEq _ _ q466) :); have q472 := (HeckeWeil.Money.stepLT _ _ _ q471 (@HeckeWeil.Money.payLt 0 _ _ _ _ q65 (@HeckeWeil.Money.payZero 1 _)
             (@HeckeWeil.Money.payLeft 1 _ _ _ q65 (@HeckeWeil.Money.payLeaf 0 1 q65)) q467) :); have q476 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q474 (HeckeWeil.Money.payRight _ _ _ q473 _ q475) q468 :); have q480 := (fun
             (q469 : q69 < q65) => have q478 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q477 (@HeckeWeil.Money.payLeft 1 q473 q93 _ q65 (@HeckeWeil.Money.payLeaf 1 1 q65)) q469 :); have q479 := (HeckeWeil.Money.stepTT _ _ _ q472
             (HeckeWeil.Money.stepTT _ _ _ q476 q478) :); (HeckeWeil.Money.crash _ q479 :) :); (HeckeWeil.Money.refuteLt _ _ q480 :)
           let q498 := HeckeWeil.Money.scale 184320000 (Real.log 1) + HeckeWeil.Money.scale 20480000 q82
           let q499 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q498
           let q500 := HeckeWeil.Money.scale 184320000 q74
           let q501 := q500 + HeckeWeil.Money.scale 184320000 q80
           let q502 := HeckeWeil.Money.scale 204800000 q81
           have q503 := HeckeWeil.Money.payRight _ _ _ q502 _ (HeckeWeil.Money.payLeaf 184320000 204800000 q79)
           have q504 := HeckeWeil.Money.payRight _ _ _ q499 _ (HeckeWeil.Money.payLeft _ _ _ q501 _ q503)
           let q505 := HeckeWeil.Money.scale 184320000 q84
           let q506 := HeckeWeil.Money.scale 20480000 q71 + q505
           let q507 := HeckeWeil.Money.scale 184320000 q83
           let q508 := HeckeWeil.Money.scale 389120000 q72 + q507
           let q509 := HeckeWeil.Money.scale 184320000 q78
           let q510 := q509 + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 184320000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)))
           let q511 := q506 + q508 + q510
           let q512 := HeckeWeil.Money.scale 184320000 q79
           have q513 := HeckeWeil.Money.payLeft _ _ _ q512 _ (HeckeWeil.Money.payLeaf 0 204800000 q81)
           have q514 := HeckeWeil.Money.payRight _ _ _ q499 _ (HeckeWeil.Money.payLeft _ _ _ q501 _ q513)
           have q515 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q511 _ q514)
           let q517 := HeckeWeil.Money.scale 0 q81 + q512
           let q518 := q517 + q501
           have q519 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q82)
           have q520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q519
           have q521 := HeckeWeil.Money.payLeft _ _ _ q511 _ (HeckeWeil.Money.payLeft _ _ _ q518 _ q520)
           have q522 := HeckeWeil.Money.payLeft _ _ _ q510 _ (@HeckeWeil.Money.payLeft 20480000 q506 _ q508 q71 (@HeckeWeil.Money.payLeft 20480000 _ _ q505 q71 (@HeckeWeil.Money.payLeaf 20480000 20480000 q71)))
           let q523 := HeckeWeil.Money.scale 40960000 q82
           let q524 := HeckeWeil.Money.scale 184320000 (Real.log 1) + q523
           let q525 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q524 + q518
           let q527 := HeckeWeil.Money.scale 40960000 q71
           have q528 := HeckeWeil.Money.payRight _ _ _ q527 _ (HeckeWeil.Money.payLeaf 0 184320000 q84)
           have q529 := HeckeWeil.Money.payLeft _ _ _ q510 _ (HeckeWeil.Money.payLeft _ _ _ q508 _ q528)
           let q530 := q527 + q164
           have q531 := HeckeWeil.Money.payRight _ _ _ q530 _ (@HeckeWeil.Money.payLeft 368640000 _ _ q507 q72 (@HeckeWeil.Money.payLeaf 389120000 368640000 q72))
           have q532 := HeckeWeil.Money.payRight _ _ _ q525 _ (HeckeWeil.Money.payLeft _ _ _ q510 _ q531)
           let q533 := HeckeWeil.Money.scale 757760000 q72 + q507
           let q534 := q530 + q533
           let q535 := q534 + q510
           have q536 := HeckeWeil.Money.payScale 184320000 2 (q525 + (q530 + q508 + q510)) (q525 + q535) q72 q532
           have q538 := HeckeWeil.Money.payLeft _ _ _ q523 _ (HeckeWeil.Money.payLeaf 0 184320000 (Real.log 1))
           have q539 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q538
           have q540 := HeckeWeil.Money.payLeft _ _ _ q535 _ (HeckeWeil.Money.payLeft _ _ _ q518 _ q539)
           have q543 := HeckeWeil.Money.payLeaf 0 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
           have q544 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _
             (HeckeWeil.Money.payRight _ _ _ q509 _ q543)
           have q545 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q523) + q518) _
             (HeckeWeil.Money.payRight _ _ _ q534 _ q544)
           have q546 := HeckeWeil.Money.payLeaf 0 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
           have q547 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q546
           let q548 := q509 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
           have q549 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payRight _ _ _ q548 _ q547)
           have q550 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q525 _ q549)
           have q551 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 184320000 _ q525 _ _ (HeckeWeil.Money.payLeft _ _ _ q518 _ q539)) q550
           have q553 := HeckeWeil.Money.payLeaf 0 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
           have q554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q553
           have q555 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payRight _ _ _ q548 _ q554)
           let q556 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405133720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q524
           let q557 := q556 + q518
           let q558 := q534 + (q548 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
           have q559 := HeckeWeil.Money.payScale 184320000 1 (q557 + (q534 + (q548 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))
             (q557 + q558) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q557 _ q555)
           have q560 := HeckeWeil.Money.payLeaf 1405133720000 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q561 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1) _ q560
           have q562 := HeckeWeil.Money.payLeft _ _ _ q518 _ (HeckeWeil.Money.payLeft _ _ _ q524 _ q561)
           have q563 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q559 (HeckeWeil.Money.payLeft _ _ _ q558 _ q562)
           have q564 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q546
           have q565 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payRight _ _ _ q548 _ q564)
           have q567 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ (HeckeWeil.Money.payLeaf 0 184320000 q78)
           have q568 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q567
           have q569 := HeckeWeil.Money.payRight _ _ _ q557 _ (HeckeWeil.Money.payRight _ _ _ q534 _ q568)
           have q570 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _
             (HeckeWeil.Money.payRight _ _ _ q262 _ q543)
           have q571 := HeckeWeil.Money.payRight _ _ _ q557 _ (HeckeWeil.Money.payRight _ _ _ q534 _ q570)
           let q572 := q262 + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
           let q573 := q572 + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
           have q574 := HeckeWeil.Money.payLeft _ _ _ q573 _ (@HeckeWeil.Money.payRight 184320000 q533 _ q530 q83 (@HeckeWeil.Money.payRight 184320000 q507 _ _ q83 (@HeckeWeil.Money.payLeaf 184320000 184320000 q83)))
           have q575 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q571 (HeckeWeil.Money.payRight _ _ _ q557 _ q574)
           have q577 := HeckeWeil.Money.payRight _ _ _ q556 _ (@HeckeWeil.Money.payRight 184320000 q501 _ q517 q80 (@HeckeWeil.Money.payRight 184320000 _ _ q500 q80 (@HeckeWeil.Money.payLeaf 184320000 184320000 q80)))
           let q578 := q527 + q505
           let q579 := q578 + q533
           let q580 := q579 + q573
           have q581 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 184320000 _ _ q557 q84 (@HeckeWeil.Money.payLeft 184320000 q534 _ q573 q84 (@HeckeWeil.Money.payLeft 184320000 q530 _ q533 q84 q528)))
             (HeckeWeil.Money.payLeft _ _ _ q580 _ q577)
           let q584 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405133720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q498
           let q585 := q500 + HeckeWeil.Money.scale 368640000 q80
           let q586 := q517 + q585
           let q587 := q584 + q586 + q580
           have q588 := HeckeWeil.Money.payScale 20480000 1 q587 (q556 + q586 + q580) q82 (@HeckeWeil.Money.payLeft 20480000 _ _ q580 q82 (@HeckeWeil.Money.payLeft 20480000 _ q556 _ q82
             (@HeckeWeil.Money.payRight 20480000 q498 q524 _ q82 q519)))
           have q589 := HeckeWeil.Money.payScale 20480000 10 q587 (q584 + (q502 + q512 + q585) + q580) q81 (@HeckeWeil.Money.payLeft 204800000 _ _ q580 q81 (@HeckeWeil.Money.payRight 204800000 q586 _ q584 q81
             (@HeckeWeil.Money.payLeft 204800000 q517 _ q585 q81 q513)))
           have q591 := HeckeWeil.Money.payRight _ _ _ q584 _ (@HeckeWeil.Money.payLeft 184320000 _ _ q501 q79 (@HeckeWeil.Money.payRight 184320000 _ q512 q502 q79 (@HeckeWeil.Money.payLeaf 0 184320000 q79)))
           have q592 := HeckeWeil.Money.payRight _ _ _ (q502 + q512) _ (@HeckeWeil.Money.payRight 184320000 _ _ q500 q80 (@HeckeWeil.Money.payLeaf 184320000 184320000 q80))
           have q593 := HeckeWeil.Money.payLeft _ _ _ q580 _ (HeckeWeil.Money.payRight _ _ _ q584 _ q592)
           have q594 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q580 _ q591) q593
           let q595 := q502 + HeckeWeil.Money.scale 0 q79
           have q596 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 q80) _ (HeckeWeil.Money.payLeaf 184320000 184320000 q74)
           have q597 := HeckeWeil.Money.payRight _ _ _ q584 _ (HeckeWeil.Money.payRight _ _ _ q595 _ q596)
           let q599 := q595 + (HeckeWeil.Money.scale 368640000 q74 + HeckeWeil.Money.scale 184320000 q80)
           have q600 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1405133720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 973742039764 1)
           have q601 := HeckeWeil.Money.payLeft _ _ _ q599 _ (HeckeWeil.Money.payLeft _ _ _ q498 _ q600)
           let q602 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1405133720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q498 + q599 + q580
           have q603 := HeckeWeil.Money.payScale 140490844 6931 q602 (q584 + q599 + q580) 1 (HeckeWeil.Money.payLeft _ _ _ q580 _ q601)
           have q604 := HeckeWeil.Money.payLeaf 1405133720000 1404908440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q605 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q604
           have q606 := HeckeWeil.Money.payLeft _ _ _ q599 _ (HeckeWeil.Money.payLeft _ _ _ q498 _ q605)
           let q607 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2810042160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q498 + q599 + q580
           have q608 := HeckeWeil.Money.payScale 140490844 10000 q602 q607 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q580 _ q606)
           have q609 := HeckeWeil.Money.payLeaf 1405336390000 1404705770000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q609
           have q611 := HeckeWeil.Money.payLeft _ _ _ q599 _ (HeckeWeil.Money.payLeft _ _ _ q498 _ q610)
           let q612 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1405336390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q498 + q599 + q580
           have q613 := HeckeWeil.Money.payScale 140470577 10000 q612 q607 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q580 _ q611)
           have q614 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1405336390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 973742039764 1)
           have q615 := HeckeWeil.Money.payLeft _ _ _ q599 _ (HeckeWeil.Money.payLeft _ _ _ q498 _ q614)
           let q616 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405336390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q498 + q599 + q580
           have q617 := HeckeWeil.Money.payScale 140470577 6932 q612 q616 1 (HeckeWeil.Money.payLeft _ _ _ q580 _ q615)
           have q620 := HeckeWeil.Money.payLeaf 1404908440000 427950000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q621 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1) _ q620
           have q622 := HeckeWeil.Money.payLeft _ _ _ q599 _ (HeckeWeil.Money.payLeft _ _ _ q498 _ q621)
           let q623 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1404908440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q498
           let q624 := q623 + q599
           let q625 := q624 + q580
           have q626 := HeckeWeil.Money.payScale 45000 9510 q625 q616 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q580 _ q622)
           have q627 := HeckeWeil.Money.payRight _ _ _ q624 _ (@HeckeWeil.Money.payRight 184320000 q573 _ q579 _ (@HeckeWeil.Money.payRight 184320000 _ _ q572 _ (@HeckeWeil.Money.payRight 184320000 _ _ _ _ q553)))
           let q628 := q579 + (q572 + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
           have q629 := HeckeWeil.Money.payScale 45000 4096 q625 (q624 + q628) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q627
           let q630 := q595 + q501
           let q631 := q623 + q630
           have q632 := HeckeWeil.Money.payRight _ _ _ q631 _ (@HeckeWeil.Money.payRight 184320000 _ q510 q579 q78 (@HeckeWeil.Money.payLeft 184320000 q572 _ _ q78 (@HeckeWeil.Money.payLeft 184320000 q262 q509 _ q78
             (HeckeWeil.Money.payLeaf 0 184320000 q78))))
           have q635 := HeckeWeil.Money.payLeft _ _ _ q510 _ (@HeckeWeil.Money.payRight 389120000 _ q533 q578 q72 (@HeckeWeil.Money.payLeft 389120000 _ _ q507 q72 (@HeckeWeil.Money.payLeaf 368640000 389120000 q72)))
           have q636 := HeckeWeil.Money.payLeaf 1404908440000 389120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q637 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1) _ q636
           have q638 := HeckeWeil.Money.payLeft _ _ _ q630 _ (HeckeWeil.Money.payLeft _ _ _ q498 _ q637)
           let q639 := HeckeWeil.Money.scale 368640000 q72 + q507
           let q640 := q578 + q639 + q510
           let q641 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405297560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q498
           have q642 := HeckeWeil.Money.payScale 389120000 1 (q631 + q640) (q641 + q630 + q640) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q640 _ q638)
           have q643 := HeckeWeil.Money.payRight _ _ _ q641 _ (@HeckeWeil.Money.payLeft 389120000 q595 _ q501 q79 (@HeckeWeil.Money.payRight 389120000 _ _ q502 q79 (@HeckeWeil.Money.payLeaf 0 389120000 q79)))
           have q644 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q642 (HeckeWeil.Money.payLeft _ _ _ q640 _ q643)
           have q646 := HeckeWeil.Money.payLeft _ _ _ q639 _ (@HeckeWeil.Money.payLeft 20480000 _ q527 q505 q71 (@HeckeWeil.Money.payLeaf 20480000 20480000 q71))
           let q647 := q502 + HeckeWeil.Money.scale 389120000 q79 + q501
           let q648 := q641 + q647
           have q649 := HeckeWeil.Money.payRight _ _ _ q648 _ (HeckeWeil.Money.payLeft _ _ _ q510 _ q646)
           have q650 := HeckeWeil.Money.payLeaf 1405297560000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q651 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1) _ q650
           have q652 := HeckeWeil.Money.payLeft _ _ _ q647 _ (HeckeWeil.Money.payLeft _ _ _ q498 _ q651)
           let q653 := q506 + q639 + q510
           let q654 := q499 + q647
           have q655 := HeckeWeil.Money.payScale 20480000 1 (q648 + q653) (q654 + q653) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q653 _ q652)
           have q656 := HeckeWeil.Money.payRight _ _ _ q506 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q507 q72 (@HeckeWeil.Money.payLeaf 368640000 20480000 q72))
           have q657 := HeckeWeil.Money.payRight _ _ _ q654 _ (HeckeWeil.Money.payLeft _ _ _ q510 _ q656)
           have q662 := fun (q482 : q71 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q72) (q483 : q74 < q78) (q484 : q74 = q79 + q80) (q485 : HeckeWeil.Money.scale 10 q81 = HeckeWeil.Money.scale 1 q82)
             (q486 : q83 = q85) (q487 : q78 = q86) (q488 : HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q489 : Real.log
             (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q490 : Real.log
             (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (q491 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
             (q492 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q493 : Real.log 1 = 0) (q494 : q84 = q87) (q495 : q71 = q88) (q496 : q79 = q89) =>
             have q516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q511 _ q504) q515 (HeckeWeil.Money.weakenEq _ _ q496) :); have q526 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q521)
             (HeckeWeil.Money.payRight _ _ _ q525 _ q522) (HeckeWeil.Money.flipEq _ _ q495) :); have q537 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q525 _ q529) q536 (HeckeWeil.Money.weakenEq _ _ q494) :);
             have q541 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q540 (@HeckeWeil.Money.payZero 184320000 _) (HeckeWeil.Money.weakenEq _ _ q493) :); have q542 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q516 q526)
             (HeckeWeil.Money.stepLL _ _ _ q537 q541) :); have q552 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q545 q551 (@HeckeWeil.Money.weakenEq _ _ q490) :); have q566 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q563
             (HeckeWeil.Money.payRight _ _ _ q557 _ q565) (@HeckeWeil.Money.flipEq _ _ q489) :); have q576 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q569 q575 (HeckeWeil.Money.weakenEq _ _ q487) :);
             have q582 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q557 _ q574) q581 (HeckeWeil.Money.weakenEq _ _ q486) :); have q583 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q552 q566)
             (HeckeWeil.Money.stepLL _ _ _ q576 q582) :); have q590 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q588 q589 (@HeckeWeil.Money.flipEq _ _ q485) :); have q598 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q594
             (HeckeWeil.Money.payLeft _ _ _ q580 _ q597) (@HeckeWeil.Money.flipEq q74 _ q484) :); have q618 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q603 q608 q492)
             (HeckeWeil.Money.payLt _ _ _ _ _ _ q613 q617 q491) :); have q619 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q590 q598) q618 :); have q633 := (HeckeWeil.Money.payLt _ _ _ _ _ _
             (@HeckeWeil.Money.payLeft 184320000 _ q624 q628 q74 (@HeckeWeil.Money.payRight 184320000 _ q599 q623 q74 (HeckeWeil.Money.payRight _ _ _ q595 _ q596))) q632 q483 :); have q634 := (HeckeWeil.Money.stepLT _ _ _
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q626 q629 q488) q633 :); have q658 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q649 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q655 q657) q482 :); have q661 := (fun (q497 : q72 ≤ q90) =>
             have q645 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q631 _ q635) q644 q497 :); have q659 := (HeckeWeil.Money.stepTL _ _ _ q634 (HeckeWeil.Money.stepLL _ _ _ q645 q658) :);
             have q660 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q542 q583) (HeckeWeil.Money.stepTT _ _ _ q619 q659) :); (HeckeWeil.Money.crash _ q660 :) :); (HeckeWeil.Money.refuteLe _ _ q661 :)
           let q666 := HeckeWeil.Money.scale 0 q68
           have q667 := HeckeWeil.Money.payLeft _ _ _ (q92 + q666) _ (HeckeWeil.Money.payLeaf 2 2 q65)
           let q668 := HeckeWeil.Money.scale 4 q65
           have q669 := HeckeWeil.Money.payRight _ _ _ q668 _ (@HeckeWeil.Money.payLeft 2 q92 _ q666 q67 (@HeckeWeil.Money.payLeaf 2 2 q67))
           have q675 := fun (q663 : q68 = q68) (q664 : q92 < q68) => have q670 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q93 q68 (@HeckeWeil.Money.payRight 2 _ q69 q92 q68 (@HeckeWeil.Money.payLeaf 0 2 q68)))
             (HeckeWeil.Money.payPlus _ _ _ _ _ _ q667 q669) (HeckeWeil.Money.weakenEq _ _ q663) :); have q671 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q67 q669) (@HeckeWeil.Money.payRight 1 _ _ q668 q68
             (@HeckeWeil.Money.payRight 1 q666 _ q92 q68 (@HeckeWeil.Money.payLeaf 0 1 q68))) q664 :); have q674 := (fun (q665 : q93 < q68) => have q672 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q65
             (@HeckeWeil.Money.payLeft 2 q93 q668 _ q65 (HeckeWeil.Money.payLeaf 2 2 q65))) (@HeckeWeil.Money.payRight 1 _ _ q93 q68 (@HeckeWeil.Money.payRight 1 _ q69 q92 q68 (@HeckeWeil.Money.payLeaf 1 1 q68))) q665 :);
             have q673 := (HeckeWeil.Money.stepLT _ _ _ q670 (HeckeWeil.Money.stepTT _ _ _ q671 q672) :); (HeckeWeil.Money.crash _ q673 :) :); (HeckeWeil.Money.refuteLt _ _ q674 :)
           have q676 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q14 q59)
           have q677 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q6) q676
           have q678 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.protectCut _ q14 q59)
           have q679 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q66) q678
           have q680 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.DB.addNP _ _ q677 q679)
           have q681 := HeckeWeil.Money.DB.mulPP _ _ q680 (scale_pos c.q)
           have q682 := HeckeWeil.Money.DB.mulPP _ _ q679 (scale_pos c.q)
           have q683 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 1) (Nat.cast 1 * (10 ^ 1)⁻¹) :))
           have q684 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
           have q685 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
           have q686 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
           have q687 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q685 q686
           have q688 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q684 q687)
           have q689 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q688) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
           have q690 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q689
           have q691 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
           have q692 := HeckeWeil.Money.NormLemma.tr _ _ _ q683 (HeckeWeil.Money.NormLemma.tr _ _ _ q690 q691)
           have q693 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q692
           have q694 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q693
           have q695 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
           have q696 := HeckeWeil.Money.Translate.rpowN (1 / L u + Arch.fogV u) 2
           have q697 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q6 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
             (@HeckeWeil.Money.NormLemma.ticomm q4 _))
           have q698 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q697
           have q699 := HeckeWeil.Money.NormLemma.tr _ _ _ q698 (HeckeWeil.Money.NormLemma.ti1' q65)
           let q700 := q4 * 100
           have q701 := HeckeWeil.Money.NormLemma.tr _ (1 * q700⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q699
           have q702 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
           have q703 := HeckeWeil.Money.NormLemma.tr _ _ _ q702 (HeckeWeil.Money.NormLemma.qp_inv 9 0)
           have q704 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q703
           have q705 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 10) (HeckeWeil.Money.NormLemma.tr _ _ _ q704 q691)
           have q706 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q700 _ q6 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
             (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q705
           have q707 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q706)
           have q708 := HeckeWeil.Money.NormLemma.tr _ _ _ q707 (HeckeWeil.Money.NormLemma.ti1' q67)
           have q709 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))
           have q710 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q700 (1 / 10)))) _ q709 q708
           have q711 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q701 q710
           have q712 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q711 (HeckeWeil.Money.NormLemma.qp_nat 1)
           have q713 := HeckeWeil.Money.NormLemma.tr _ _ _ q712 (HeckeWeil.Money.NormLemma.rpnat q68 1)
           have q714 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (1 / L u) (@HDiv.hDiv ℝ ℝ ℝ _ 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10)))) (Nat.cast 2)) _ q696 q713
           have q715 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q694 q695) q714
           have q716 := HeckeWeil.Money.NormLemma.tr _ _ _ q715 (@HeckeWeil.Money.NormLemma.tr _ _ q77 (@HeckeWeil.Money.NormLemma.tiass _ q2 q75) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q76 (@HeckeWeil.Money.NormLemma.rr _)
             (@HeckeWeil.Money.NormLemma.ticomm q2 q75)))
           have q717 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q700 _ q6 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
             (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q693
           have q718 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q717)
           have q719 := HeckeWeil.Money.NormLemma.tr _ _ _ q718 (HeckeWeil.Money.NormLemma.ticomm q2 q67)
           have q720 := HeckeWeil.Money.Translate.rdiv q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)
           have q721 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q700 0.1))) _ q720 q719
           have q725 := HeckeWeil.Money.stepTL _ _ _ q53 (HeckeWeil.Money.flipEq _ _ q56)
           have q726 := HeckeWeil.Money.DB.logPosLe _ _ q725 (HeckeWeil.Money.weakenEq _ _ q56)
           have q727 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
           have q728 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
           have q730 := fun (q1 : (@Not (@LE.le ℝ _ (q2 * 0.1 * (1 / L u + Arch.fogV u) ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))) :)) => have q722 := (HeckeWeil.Money.Translate.no _ _
             (HeckeWeil.Money.Translate.r_le _ _ _ _ q716 q721) q1 :); have q723 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.refuteLe _ _ q722) :); have q724 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepTL _ _ _ q682 q723) :);
             have q729 := (HeckeWeil.Money.protectCut _ q440 (HeckeWeil.Money.protectCut _ q465) (HeckeWeil.Money.protectCut _ q481) (HeckeWeil.Money.protectCut _ q662) (HeckeWeil.Money.protectCut _ q675)
             (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q15 2) HeckeWeil.Money.DB.onePos q26) q58 (HeckeWeil.Money.DB.addNP _ _ q677 q679)
             (HeckeWeil.Money.DB.mulLogP _ _ q681) q724 q726 (HeckeWeil.Money.DB.rpLog _ _ _ q51 q52) (@HeckeWeil.Money.DB.logPosLe _ q33 (@Real.exp_pos _) q35) q727 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
             (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl) (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) (HeckeWeil.Money.LogConst.ratLog 0 9) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (scale_pos c.q)
             (HeckeWeil.Money.refuteLe _ _ q722) (@Real.log_exp _) q728 (HeckeWeil.Money.DB.powLog q68 2) (HeckeWeil.Money.NormLemma.rr q68) (Real.log_inv q6) (Real.log_inv q66) (HeckeWeil.Money.DB.mulScale 99 0 q4) :);
             (HeckeWeil.Money.badPair _ _ q60 q729 :)
           exact Classical.byContradiction q730))
  · intro r
    rw [k.shows]
    exact .view (g r).fine
  · intro r
    rw [k.shows]
    intro _ a b e
    exact c.S.tie.stable_view_bop _ (k.good 1 r) a fun σ =>
      p.fresh_padded _ (a σ) (b σ) (e σ)
  · intro r
    rw [k.shows]
    exact uncolored_recipe T dI (g r)
  · exact (tally_balance k p.simple_padded p.cap_padded (fun r => (g r).fine)).trans
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1 qi2 qi3 qi4
           let q2 := WC.Bundle.mass (critical c)
           let q3 := Square.tape c.S.toSquare
           have q4 := @Tape.fullR (ActDataV.script d) c.S.toSquare q3
           have q5 := @instFThOfFlagTheory (Tape.Cut q3) qi2
           let q6 := scale c.q
           have q7 := @Square.instValidTape (ActDataV.script d) qi1 c.S.toSquare
           let q8 := spread (Tape.ht q3) (Arch.PreparedV.padded p)
           let q9 : ℝ := Nat.cast u.base.t
           let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q9
           let q11 := Real.log q10
           let q12 := HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 q11
           let q13 := Real.log q9
           let q14 := HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 q13
           let q15 := q12 + q14
           let q16 := q15 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q17 : ℝ := Nat.cast (Param.r u.base)
           let q18 := Real.log q17
           let q19 := HeckeWeil.Money.NormLemma.qp 99 0 * q18
           let q20 := q19 ^ 4
           let q21 := q20 * q6
           let q22 := Real.log q21
           let q23 := HeckeWeil.Money.scale 1774592 q22
           let q24 := q23 + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q25 := Real.log q20
           have q26 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1774592 q25)
           have q27 := HeckeWeil.Money.payLeft _ _ _ q16 _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q26)
           let q28 := HeckeWeil.Money.scale 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000603862366078962029754396871351556413904125952 1 + HeckeWeil.Money.scale 1774592 q18
           let q29 := q28 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q30 := q17 * q6
           let q31 := Real.log q30
           let q32 := HeckeWeil.Money.scale 1774592 q31
           let q33 := HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log 1) + q32
           let q34 := Real.log q6
           let q35 := HeckeWeil.Money.scale 1774592 q34
           let q36 := Real.log q18
           let q37 := HeckeWeil.Money.scale 603862366078962029754396871351556413904125952 q36
           let q38 := Real.log q19
           let q39 := HeckeWeil.Money.scale 7098368 q38
           let q40 := q37 + q39
           let q41 := q35 + q40
           let q42 := q33 + q41
           let q43 := q29 + q42
           have q44 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payRight 7098368 q40 _ q35 q38 (@HeckeWeil.Money.payRight 7098368 q39 _ q37 q38 (@HeckeWeil.Money.payLeaf 7098368 7098368 q38)))
           let q45 := HeckeWeil.Money.scale 0 q25
           let q46 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q45
           let q47 := q46 + q24
           let q48 := q47 + q16
           have q49 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q29 _ q44)
           let q50 := HeckeWeil.Money.scale 14196736 q38
           let q51 := q37 + q50
           let q52 := q35 + q51
           let q53 := q33 + q52
           let q54 := q29 + q53 + q48
           have q55 := HeckeWeil.Money.payScale 1774592 4 (q43 + q48) q54 q38 q49
           have q56 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q43 _ q27) q55 (@HeckeWeil.Money.weakenEq q25 _ (@HeckeWeil.Money.DB.powLog q19 4))
           have q57 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
           have q58 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592 q18) _ q57
           have q59 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q58
           have q60 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q59)
           let q61 := HeckeWeil.Money.scale 603862366078962029754396871351556413904125952 1 + HeckeWeil.Money.scale 1774592 q18
           let q62 := q61 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q63 := q62 + q53
           let q64 := q63 + q48
           have q65 := HeckeWeil.Money.payScale 603862366078962029754396871351556413897027584 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q64 q54 1 q60
           have q66 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
           have q67 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q66
           have q68 := HeckeWeil.Money.payLeft _ _ _ q53 _ (HeckeWeil.Money.payRight _ _ _ q61 _ q67)
           have q69 := HeckeWeil.Money.payScale 603862366078962029754396871351556413897027584 1 q64 (q61 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q53 + q48) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (HeckeWeil.Money.payLeft _ _ _ q48 _ q68)
           have q70 := HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q69 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
           have q71 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           have q72 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q71
           have q73 := HeckeWeil.Money.payRight _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q72)
           have q74 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q68) (HeckeWeil.Money.payRight _ _ _ q63 _ q73) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
           have q75 := HeckeWeil.Money.payRight _ _ _ q62 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413889929216 q33 _ q52 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413889929216 _ _ q32 _
             (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 603862366078962029754396871351556413889929216 _)))
           let q76 := q15 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q77 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 603862366078962029754396871351556413889929216 _) (HeckeWeil.Money.payLeft _ _ _ (q47 + q76) _ q75) (HeckeWeil.Money.flipEq _ _ Real.log_one)
           have q78 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q56 q70) (HeckeWeil.Money.stepLL _ _ _ q74 q77)
           have q79 := HeckeWeil.Money.payLeft _ _ _ q76 _ (@HeckeWeil.Money.payLeft 7098368 _ q46 q24 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q45 _ (@HeckeWeil.Money.payLeaf 0 7098368 _)))
           let q80 := HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055440230906 (Real.log 1) + q32 + q52
           let q81 := q62 + q80
           have q82 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
           have q83 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q82
           have q84 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q83
           let q85 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q45
           let q86 := q85 + q24
           have q87 := HeckeWeil.Money.payRight _ _ _ q86 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q84)
           let q88 := q15 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q89 := q86 + q88
           let q90 := q81 + q89
           have q91 := HeckeWeil.Money.payScale 7098368 1 (q81 + (q86 + q76)) q90 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q81 _ q87)
           have q92 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
           have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q92
           have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q93
           have q95 := HeckeWeil.Money.payRight _ _ _ q86 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q94)
           have q96 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q91 (HeckeWeil.Money.payRight _ _ _ q81 _ q95)
           have q97 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q79) q96 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
           have q98 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q98
           have q100 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q61 _ q99)
           let q101 := q61 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621341556736
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q102 := HeckeWeil.Money.payScale 7098368 2 q90 (q101 + q80 + q89) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q89 _ q100)
           have q103 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055440230906 7098368 (Real.log 1)
           have q104 := HeckeWeil.Money.payLeft _ _ _ q52 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q103)
           have q105 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q104)
           have q106 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q95) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q102 q105) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
           let q107 := HeckeWeil.Money.scale 0 q34
           let q108 := q107 + q51
           have q109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413904125952 1) _ (HeckeWeil.Money.payLeaf 0 1774592 q18)
           have q110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621341556736
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q109
           have q111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274
             (Real.log 1) + q32 + q108) _ q110
           have q112 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payLeaf 0 1774592 q34)
           have q113 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274
             (Real.log 1) + q32) _ q112
           have q114 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q113)
           have q115 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q89 _ q111) q114
           let q116 := HeckeWeil.Money.scale 0 q18
           let q117 := HeckeWeil.Money.scale 603862366078962029754396871351556413904125952 1 + q116
           let q118 := q117 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621341556736
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274 (Real.log 1)) _
             (HeckeWeil.Money.payLeaf 1774592 1774592 q31)
           have q120 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payLeft _ _ _ q108 _ q119)
           have q121 := HeckeWeil.Money.DB.rpPos _ q9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
           have q122 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q9 q9
             (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q9)))
           have q123 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q17) q122
           have q124 := HeckeWeil.Money.Translate.yes _ _ q123 (Param.r_eq u.base)
           have q125 := HeckeWeil.Money.stepTL _ _ _ q121 (HeckeWeil.Money.flipEq _ _ q124)
           have q126 := HeckeWeil.Money.DB.mulPP _ _ q125 (scale_pos c.q)
           have q127 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q126)
           have q128 := HeckeWeil.Money.payLe _ _ _ _ _ _ q115 (HeckeWeil.Money.payLeft _ _ _ q89 _ q120) q127
           let q129 := HeckeWeil.Money.scale 0 q13
           let q130 := q12 + q129 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q131 := HeckeWeil.Money.payLeft _ _ _ q130 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ q24 q85 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ q23 _
             (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 603862366078962029754396871351556413897027584 _)))
           let q132 := HeckeWeil.Money.scale 3549184 q31
           let q133 := HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274 (Real.log 1) + q132
           let q134 := q118 + (q133 + q108)
           have q135 := HeckeWeil.Money.payLeaf 0 603862366078962029754396871351556413897027584 q13
           have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q12 _ q135)
           have q137 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q86 _ q136)
           have q138 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q134 _ q131) q137
           let q139 := q23 + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q140 := q85 + q139
           have q141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413897027584 q12 _ q129 q11
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 603862366078962029754396871351556413897027584 q11))
           have q142 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q141)
           have q143 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
           have q153 := fun (q144 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q145 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q147 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
             (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q144 :);
             have q148 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
             (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q145 :); have q152 := (fun (q146 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
             have q150 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q149 q146 :);
             have q151 := (HeckeWeil.Money.stepTT _ _ _ q147 (HeckeWeil.Money.stepTT _ _ _ q148 q150) :); (HeckeWeil.Money.crash _ q151 :) :); (HeckeWeil.Money.refuteLt _ _ q152 :)
           have q154 := HeckeWeil.Money.protectCut _ q153 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
           have q155 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
             (HeckeWeil.Money.Bridge.dyadic _ _ _ q143 2) HeckeWeil.Money.DB.onePos q154
           have q156 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
           have q157 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
           have q158 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q157
           have q159 := HeckeWeil.Money.NormLemma.tr _ _ _ q158 (@HeckeWeil.Money.NormLemma.ti1' _)
           have q160 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q159
           have q161 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q160) (HeckeWeil.Money.NormLemma.rr q9)
           have q162 := HeckeWeil.Money.Translate.yes _ _ q161 (Param.t_big u.base)
           have q163 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q162
           have q164 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q155 q163)
           have q165 := HeckeWeil.Money.payLe _ _ _ _ _ _ q138 q142 (HeckeWeil.Money.flipEq _ _ q164)
           have q166 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payLeaf 7098368 7098368 q38)
           have q167 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q166)
           let q168 := HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 q11
           let q169 := q168 + q129 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q170 := HeckeWeil.Money.payLeft _ _ _ (q140 + q169) _ (HeckeWeil.Money.payRight _ _ _ q118 _ q167)
           have q171 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           have q172 := HeckeWeil.Money.payLeft _ _ _ q139 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q171)
           have q173 := HeckeWeil.Money.payRight _ _ _ (q118 + (q133 + (q107 + q40))) _ (HeckeWeil.Money.payLeft _ _ _ q169 _ q172)
           have q174 := HeckeWeil.Money.payRight _ _ _ q133 _ (@HeckeWeil.Money.payRight 7098368 q40 _ q107 q36 (@HeckeWeil.Money.payLeft 7098368 q37 _ q39 q36
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 7098368 q36)))
           have q175 := HeckeWeil.Money.payLeft _ _ _ (q46 + q139 + q169) _ (HeckeWeil.Money.payRight _ _ _ q118 _ q174)
           have q182 := fun (q178 : q19 ≤ 0) => have q181 := (fun (q179 : 0 < q18) => have q180 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q18) q179 :); (HeckeWeil.Money.absurdLt _ _ q180 q178 :) :);
             (HeckeWeil.Money.refuteLt _ _ q181 :)
           have q185 := fun (q176 : 0 < q18) => have q184 := (fun (q177 : q19 ≤ 0) => HeckeWeil.Money.badPair _ _ q176 (HeckeWeil.Money.protectCut _ q182 q177) :); (HeckeWeil.Money.refuteLe _ _ q184 :)
           let q187 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
           have q190 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q187) _ (HeckeWeil.Money.payLeaf 0 1 q10)
           have q191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q18) _ q190
           have q192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q10) _ (HeckeWeil.Money.payLeaf 1 1 q187)
           have q193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q18) _ q192
           have q198 := fun (q186 : q187 = q10) (q188 : q187 ≤ q18) => have q194 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q191 q193 (HeckeWeil.Money.flipEq _ _ q186) :); have q197 := (fun (q189 : q18 < q10) =>
             have q195 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q187 q18 q193 (@HeckeWeil.Money.payLeft 1 _ _ _ q18 (@HeckeWeil.Money.payLeaf 1 1 q18)) q188) (@HeckeWeil.Money.payLt 0 _ _ _ q18 q10
             (@HeckeWeil.Money.payLeft 1 _ _ _ q18 (@HeckeWeil.Money.payLeaf 1 1 q18)) q191 q189) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q194 q195) :) :); (HeckeWeil.Money.refuteLt _ _ q197 :)
           have q199 := HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q200 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
           have q201 := HeckeWeil.Money.DB.logPosLe _ _ q121 (HeckeWeil.Money.flipEq _ _ q124)
           have q202 := HeckeWeil.Money.protectCut _ q198 (HeckeWeil.Money.DB.rpLog _ _ _ q199 q200) q201
           have q203 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q10) _ _ _ (HeckeWeil.Money.Bridge.right q18) (HeckeWeil.Money.DB.mulPP _ _ q155 q163) q202
           have q204 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q185 q203)
           have q205 := HeckeWeil.Money.payLe _ _ _ _ _ _ q170 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q173 q175) (HeckeWeil.Money.weakenEq _ _ q204)
           have q206 := HeckeWeil.Money.stepLL _ _ _ q128 (HeckeWeil.Money.stepLL _ _ _ q165 q205)
           have q207 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q97 q106) q206
           have q208 := HeckeWeil.Money.payLeft _ _ _ q169 _ (@HeckeWeil.Money.payRight 1774592 _ q139 q46 q22 (@HeckeWeil.Money.payLeft 1774592 _ q23 _ q22 (@HeckeWeil.Money.payLeaf 0 1774592 q22)))
           let q209 := HeckeWeil.Money.scale 603862366078962029754396871351556413911224320 q36 + q39
           let q210 := q118 + (q133 + (q107 + q209))
           let q211 := HeckeWeil.Money.scale 1774592 q25
           let q212 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q211
           let q213 := HeckeWeil.Money.scale 0 q22
           let q214 := q212 + (q213 + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))))
           let q215 := q214 + q169
           have q216 := HeckeWeil.Money.payLeft _ _ _ q215 _ (@HeckeWeil.Money.payRight 1774592 _ _ q118 q34 (@HeckeWeil.Money.payRight 1774592 _ _ q133 q34 (@HeckeWeil.Money.payLeft 1774592 q107 q35 q209 q34
             (HeckeWeil.Money.payLeaf 0 1774592 q34))))
           have q217 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1774592 _ _ q210 q25 (@HeckeWeil.Money.payLeft 1774592 _ _ q169 q25 (@HeckeWeil.Money.payLeft 1774592 q46 _ _ q25 q26))) q216
           have q218 := HeckeWeil.Money.DB.evenPos _ 4 (HeckeWeil.Money.protectCut _ q185 q203)
           have q219 := HeckeWeil.Money.DB.mulPP _ _ q218 (scale_pos c.q)
           have q220 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q219)
           have q221 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q210 _ q208) q217 q220
           let q222 := q35 + q209
           let q223 := q133 + q222
           have q224 := HeckeWeil.Money.payLeaf 14196736 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q224
           have q226 := HeckeWeil.Money.payLeft _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q117 _ q225)
           let q227 := q117 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q223 + q215
           let q228 := q118 + q223
           have q229 := HeckeWeil.Money.payScale 871122859317602466466238995025326621317120000000000000000000000000000000000000000000000000000000000087112285931760246646623899502532662132736 10000 q227 (q228 + q215) (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q215 _ q226)
           have q230 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000603862366078962029754396871351556413904125952 1
           have q231 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
             (HeckeWeil.Money.payLeft _ _ _ q116 _ q230)
           have q232 := HeckeWeil.Money.payLeft _ _ _ q215 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q231)
           let q233 := HeckeWeil.Money.scale 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1 + q116
           let q234 := q233 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q235 := q234 + q223
           have q236 := HeckeWeil.Money.payScale 871122859317602466466238995025326621317120000000000000000000000000000000000000000000000000000000000087112285931760246646623899502532662132736 6932 q227 (q235 + q215) 1 q232
           have q237 := HeckeWeil.Money.payLt _ _ _ _ _ _ q229 q236 HeckeWeil.Money.LogConst.upper
           have q238 := HeckeWeil.Money.payRight _ _ _ q235 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ q169 q214 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ _ _
             (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413897027584 _ _ _ _ q71)))
           have q239 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q168 _ q135)
           have q240 := HeckeWeil.Money.payRight _ _ _ q235 _ (HeckeWeil.Money.payRight _ _ _ q214 _ q239)
           have q241 := HeckeWeil.Money.payLe _ _ _ _ _ _ q238 q240 (@HeckeWeil.Money.DB.logPosLe _ q9 (@Real.exp_pos _) q162)
           have q242 := HeckeWeil.Money.payRight _ _ _ q234 _
             (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _ q133 q222 _
             (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _ _ q132 _
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _)))
           let q243 := q168 + q14 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q244 := q214 + q243
           let q245 := HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log 1) + q132 + q222
           have q246 := HeckeWeil.Money.payLeaf 14196736 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q247 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q246
           have q248 := HeckeWeil.Money.payLeft _ _ _ q245 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q247)
           let q249 := q233 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641564498426
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q250 := q249 + q245
           have q251 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 1 (q234 + q245 + q244) (q250 + q244)
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q244 _ q248)
           have q252 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690
             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q253 := HeckeWeil.Money.payRight _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q252)
           have q254 := HeckeWeil.Money.payRight _ _ _ q250 _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q253)
           have q260 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
           have q264 := fun (q255 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q256 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q258 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
             (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q255 :);
             have q259 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
             (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q256 :); have q263 := (fun (q257 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
             have q261 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q260 q257 :);
             have q262 := (HeckeWeil.Money.stepTT _ _ _ q258 (HeckeWeil.Money.stepTL _ _ _ q259 q261) :); (HeckeWeil.Money.crash _ q262 :) :); (HeckeWeil.Money.refuteLe _ _ q263 :)
           have q265 := HeckeWeil.Money.protectCut _ q264 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
           have q266 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
             (HeckeWeil.Money.Bridge.dyadic _ _ _ q143 1) HeckeWeil.Money.DB.onePos q265
           have q267 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q244 _ q242) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 q254) q266
           have q268 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q221 q237) (HeckeWeil.Money.stepLT _ _ _ q241 q267)
           have q269 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106
             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q270 := HeckeWeil.Money.payRight _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q269)
           have q271 := HeckeWeil.Money.payRight _ _ _ q250 _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q270)
           have q272 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106
             (Real.log 1)
           have q273 := HeckeWeil.Money.payLeft _ _ _ q222 _ (HeckeWeil.Money.payLeft _ _ _ q132 _ q272)
           let q274 := q213 + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q275 := q212 + q274
           have q276 := HeckeWeil.Money.payLeft _ _ _ (q275 + q243) _ (HeckeWeil.Money.payRight _ _ _ q249 _ q273)
           have q285 := fun (q277 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q278 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q280 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
             (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q277 :);
             have q281 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
             (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q278 :); have q284 := (fun (q279 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q282 := (HeckeWeil.Money.stepTL _ _ _ q281
             (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q279) :);
             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q280 q282) :) :); (HeckeWeil.Money.refuteLe _ _ q284 :)
           have q286 := HeckeWeil.Money.protectCut _ q285 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
           have q287 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q143 _ _ _ (HeckeWeil.Money.Bridge.right 1) q155 q286
           have q288 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 603862366078962029754396871351556413897027584 q11
           have q289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q14 _ q288)
           let q290 := HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log 1) + q132
           have q291 := HeckeWeil.Money.payRight _ _ _ (q249 + (q290 + q222)) _ (HeckeWeil.Money.payRight _ _ _ q275 _ q289)
           have q292 := HeckeWeil.Money.payRight _ _ _ q290 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q209 _ q35 q36 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413897027584 _ _ q39 q36
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413911224320 603862366078962029754396871351556413897027584 q36)))
           let q293 := q15 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q294 := q275 + q293
           have q295 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payRight _ _ _ q249 _ q292)
           have q296 := HeckeWeil.Money.payLe _ _ _ _ _ _ q291 q295 (@HeckeWeil.Money.Bridge.cmpLe _ q10 q11 (HeckeWeil.Money.Bridge.right q10) _ q18 q36 (HeckeWeil.Money.Bridge.right q18) (HeckeWeil.Money.DB.mulPP _ _ q155 q163) q202)
           have q297 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q271 q276 q287) q296
           have q298 := HeckeWeil.Money.payRight _ _ _ q290 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413904125952 q40 _ q35 q36 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q37 _ q39 q36
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 603862366078962029754396871351556413904125952 q36)))
           let q299 := HeckeWeil.Money.scale 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000603862366078962029754396871351556413904125952 1 + q116
           let q300 := q299 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q301 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payRight _ _ _ q300 _ q298)
           let q302 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904 q36
           let q303 := q35 + (q302 + q39)
           let q304 := q290 + q303
           have q305 := HeckeWeil.Money.payLeaf 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000603862366078962029754396871351556413904125952 603862366078962029754396871351556413904125952 1
           have q306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q116 _ q305)
           have q307 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payLeft _ _ _ q304 _ q306)
           have q308 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641564498426 77294382858107139808562799532999220979728121856
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q308
           have q310 := HeckeWeil.Money.payLeft _ _ _ q304 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q309)
           let q311 := q249 + q304 + q294
           have q312 := HeckeWeil.Money.payScale 603862366078962029754396871351556413904125952 128 q311 (q233 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q304 + q294) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q294 _ q310)
           have q313 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q301 q307) (HeckeWeil.Money.payNeg _ _ _ _ q312)
           let q314 := q290 + q41
           let q315 := q36 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q316 := HeckeWeil.Money.payScale 1774592 340282366920938463463374607431768211456 (q300 + q314 + q294) q311 q315 q313
           have q317 := HeckeWeil.Money.payLeft _ _ _ q294 _ (@HeckeWeil.Money.payLeft 1774592 q300 _ q314 q18 (@HeckeWeil.Money.payLeft 1774592 q299 q28 _ q18 (@HeckeWeil.Money.payRight 1774592 q116 _ _ q18
             (HeckeWeil.Money.payLeaf 0 1774592 q18))))
           have q318 := HeckeWeil.Money.payLe _ _ _ _ _ _ q316 q317 (@HeckeWeil.Money.Bridge.tangent _ q18 q36 (HeckeWeil.Money.Bridge.right q18) 128 q203)
           have q319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log 1)) _
             (HeckeWeil.Money.payLeaf 1774592 1774592 q31)
           let q320 := q28 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q321 := HeckeWeil.Money.payRight _ _ _ q320 _ (HeckeWeil.Money.payLeft _ _ _ q41 _ q319)
           have q322 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282 1774592 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q322
           have q324 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q323)
           let q325 := q28 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621294394874
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q42
           have q326 := HeckeWeil.Money.payScale 1774592 1 (q320 + q42 + q294) (q325 + q294) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q294 _ q324)
           have q327 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1774592 q22)
           have q328 := HeckeWeil.Money.payLeft _ _ _ q293 _ (HeckeWeil.Money.payRight _ _ _ q212 _ q327)
           have q329 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q326 (HeckeWeil.Money.payRight _ _ _ q325 _ q328)
           let q331 := HeckeWeil.Money.NormLemma.qp 199999999999999999999 0 * q2
           let q332 := q331 + q8
           let q338 := HeckeWeil.Money.scale 2 q21
           let q339 := HeckeWeil.Money.scale 2 q8
           have q340 := HeckeWeil.Money.payLeft _ _ _ q339 _ (HeckeWeil.Money.payLeaf 2 2 q331)
           have q341 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q332 + (HeckeWeil.Money.scale 2 q30 + q338)) _ q340
           let q342 := HeckeWeil.Money.scale 4 q331
           have q343 := HeckeWeil.Money.payRight _ _ _ q342 _ (HeckeWeil.Money.payLeaf 2 2 q8)
           have q344 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q332 + (HeckeWeil.Money.scale 2 q30 + q338)) _ q343
           have q346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q332) _ (@HeckeWeil.Money.payLeft 2 _ _ q338 q30 (@HeckeWeil.Money.payLeaf 0 2 q30))
           have q347 := HeckeWeil.Money.payRight _ _ _ (q342 + HeckeWeil.Money.scale 4 q8) _ q346
           let q349 := q342 + q339
           let q350 := HeckeWeil.Money.scale 2 q332
           have q351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q30) _ (HeckeWeil.Money.payLeaf 2 2 q21)
           have q352 := HeckeWeil.Money.payRight _ _ _ q349 _ (HeckeWeil.Money.payRight _ _ _ q350 _ q351)
           let q355 := HeckeWeil.Money.scale 4 q21
           have q356 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payLeaf 0 1 q30)
           have q357 := HeckeWeil.Money.payRight _ _ _ q349 _ (HeckeWeil.Money.payRight _ _ _ q350 _ q356)
           let q359 := HeckeWeil.Money.scale 2 q331
           let q360 := q359 + q339
           let q361 := HeckeWeil.Money.scale 1 q30
           have q362 := HeckeWeil.Money.payScale 1 2 (q360 + (q350 + (q361 + q338))) (q360 + (q350 + (q361 + q355))) q21 (@HeckeWeil.Money.payRight 2 _ _ _ q21 (@HeckeWeil.Money.payRight 2 _ _ q350 q21
             (@HeckeWeil.Money.payRight 2 q338 q355 _ q21 (HeckeWeil.Money.payLeaf 2 2 q21))))
           have q363 := HeckeWeil.Money.payRight _ _ _ q360 _ (@HeckeWeil.Money.payRight 1 _ _ q350 q30 (@HeckeWeil.Money.payLeft 1 q361 _ q338 q30 (@HeckeWeil.Money.payLeaf 1 1 q30)))
           have q367 := fun (q330 : q332 = q332) (q333 : q30 < q332) (q334 : q8 ≤ q21) (q335 : 0 < q30) (q336 : q331 ≤ 0) => have q345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q332
             (@HeckeWeil.Money.payLeft 2 _ _ _ q332 (@HeckeWeil.Money.payLeaf 0 2 q332))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q341 q344) (HeckeWeil.Money.weakenEq _ _ q330) :); have q348 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q347
             (@HeckeWeil.Money.payRight 2 _ _ _ q332 (@HeckeWeil.Money.payLeft 2 _ _ _ q332 (@HeckeWeil.Money.payLeaf 0 2 q332))) q333 :); have q353 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (@HeckeWeil.Money.payLeft 2 _ _ _ q8 q343) q352 q334 :); have q354 := (HeckeWeil.Money.stepLT _ _ _ q345 (HeckeWeil.Money.stepTL _ _ _ q348 q353) :); have q358 := (HeckeWeil.Money.payLt _ _ _ _ _ _
             (@HeckeWeil.Money.payZero 1 _) q357 q335 :); have q366 := (fun (q337 : q338 < q30) => have q364 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 2 _ _ _ q331 _ (@HeckeWeil.Money.payLeft 2 _ q349 _ q331 q340)
             (@HeckeWeil.Money.payZero 2 _) q336) (HeckeWeil.Money.payLt _ _ _ _ _ _ q362 q363 q337) :); have q365 := (HeckeWeil.Money.stepTT _ _ _ q354 (HeckeWeil.Money.stepTT _ _ _ q358 q364) :); (HeckeWeil.Money.crash _ q365 :) :);
             (HeckeWeil.Money.refuteLt _ _ q366 :)
           have q368 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
           have q369 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
           have q370 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
           have q371 := HeckeWeil.Money.NormLemma.tr _ _ _ q368 (HeckeWeil.Money.NormLemma.tr _ _ _ q369 q370)
           have q372 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q371
           have q373 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q372
           have q374 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
           have q375 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q373 q374)
           have q376 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q375)
           have q377 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
           have q378 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q375 (HeckeWeil.Money.NormLemma.tr _ _ _ q376 q377)
           have q379 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 99999999999999999999 0 199999999999999999999 0 rfl
           have q380 := HeckeWeil.Money.NormLemma.tr _ (OfScientific.ofScientific 1 false 20 + - -OfScientific.ofScientific 1 false 20) _ (HeckeWeil.Money.Translate.rsub C0 (-C0)) (HeckeWeil.Money.NormLemma.tr _ _ _ q378 q379)
           have q381 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q380 (HeckeWeil.Money.NormLemma.rr q2)
           have q382 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q381 (HeckeWeil.Money.NormLemma.rr q8)
           have q383 := HeckeWeil.Money.Translate.r_le _ (q6 * X u) _ _ q382 (HeckeWeil.Money.NormLemma.ticomm q6 q17)
           have q385 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q19 (@HeckeWeil.Money.NormLemma.co₂ _ q18 q18 _ _ (@HeckeWeil.Money.NormLemma.rr q18) (@HeckeWeil.Money.NormLemma.qp_nat 99))
             (@HeckeWeil.Money.NormLemma.ticomm q18 _)) (HeckeWeil.Money.NormLemma.qp_nat 3)
           have q386 := HeckeWeil.Money.NormLemma.tr _ _ _ q385 (HeckeWeil.Money.NormLemma.rpnat q19 3)
           have q387 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q18 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 4) q386
           have q388 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q387
           have q389 := HeckeWeil.Money.NormLemma.tr _ _ _ q388 (HeckeWeil.Money.NormLemma.ticomm q6 q20)
           have q390 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q389
           have q391 := @ActDataV.nf u d
           have q392 := @ActDataV.gal u d
           have q393 := @Tensor._proof_1 u d
           have q394 := @TensorModel.tensor qi2 (VPlace (ActDataV.script d).K d.arena.p) (Fee (ActDataV.script d)) VPlace.instFintype VPlace.weight (site c) T
           have q395 := @Arch.PreparedV.height_padded qi2 _ _ _ _ _ q7 _ _ _ _ _ _ qi4 _ _ p (@Model.calibrated _ qi1 qi2 _ q394)
           let q397 := q25 + q34
           let q398 := Real.log q2
           let q399 := Real.log q331
           let q400 := Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + q398
           let q401 := q18 + q34
           let q402 := HeckeWeil.Money.scale 4 q38
           let q403 := HeckeWeil.Money.scale 1 q19
           let q404 := HeckeWeil.Money.scale 100 q18
           have q434 := HeckeWeil.Money.DB.scaleSame 199999999999999999999 0 q2
           have q437 := fun (q432 : 0 < q331) => have q436 := (fun (q433 : q2 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q434 q433) q432 :); (HeckeWeil.Money.refuteLe _ _ q436 :)
           have q441 := fun (q396 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q10 ≤ q18 → Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0) < 1 → q22 = q397 → q398 ≤ q22 → q399 = q400 → q31 = q401 → 0 < q30 → q18 ≤ q187 → q187 = q10 → Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13 → HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → 0 ≤ q9 → q8 ≤ q21 → q30 < q332 → Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q25 = q402 → q403 = q404 → q332 = q332 → q19 ≤ 0)
             (q405 : q22 = q397) (q406 : 0 < q19) (q407 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q408 : q10 ≤ q18) (q409 : Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q410 : q31 = q401) (q411 : 0 < q30) (q412 : q18 ≤ q187) (q413 : q187 = q10) (q414 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13) (q415 : HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q416 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q417 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0)) (q418 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q419 : Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q420 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q421 : Real.log 1 = 0) (q422 : 0 ≤ q9) (q423 : q8 ≤ q21) (q424 : q2 ≤ q21) (q425 : q30 < q332) (q426 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (q427 : HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
             (q428 : q25 = q402) (q429 : q403 = q404) (q430 : q332 = q332) => have q440 := (fun (q431 : 0 < q331) => have q438 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q437 q431) q424 :);
             have q439 := (q396 q407 q408 q409 q405 q438 (HeckeWeil.Money.DB.mulLogP _ _ q431) q410 q411 q412 q413 q414 q415 q416 q417 q418 q419 q420 q421 q422 q423 q425 q426 q427 q428 q429 q430 :);
             (HeckeWeil.Money.badPair _ _ q406 q439 :) :); (HeckeWeil.Money.refuteLt _ _ q440 :)
           let q444 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q399
           have q474 := HeckeWeil.Money.payRight _ _ _ q134 _ (@HeckeWeil.Money.payLeft 1774592 _ _ q88 q25 (@HeckeWeil.Money.payLeft 1774592 q85 _ q274 q25 (@HeckeWeil.Money.payRight 1774592 q45 q211 _ q25
             (HeckeWeil.Money.payLeaf 0 1774592 q25))))
           have q475 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q474 (@HeckeWeil.Money.payLeft 1774592 q134 _ _ q34 (@HeckeWeil.Money.payRight 1774592 _ _ q118 q34 (@HeckeWeil.Money.payRight 1774592 q108 q52 q133 q34 q112)))
           let q477 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q211 + q274 + q88
           have q478 := HeckeWeil.Money.payLeft _ _ _ q477 _ (@HeckeWeil.Money.payRight 7098368 _ _ q118 q38 (@HeckeWeil.Money.payRight 7098368 q41 q52 q133 q38 (@HeckeWeil.Money.payRight 7098368 q40 q51 q35 q38 q166)))
           have q479 := HeckeWeil.Money.payRight _ _ _ (q118 + (q133 + q41)) _ (@HeckeWeil.Money.payLeft 7098368 _ q275 q88 _ (@HeckeWeil.Money.payLeft 7098368 _ q212 q274 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q211 _ q171)))
           have q480 := HeckeWeil.Money.payRight _ _ _ q35 _ (@HeckeWeil.Money.payLeft 7098368 q37 _ q39 q36 (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 7098368 q36))
           have q481 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q480)
           have q482 := HeckeWeil.Money.payLeft _ _ _ (q275 + q88) _ q481
           have q486 := HeckeWeil.Money.payLeft _ _ _ q130 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ q274 q212 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ q213 _
             (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 603862366078962029754396871351556413897027584 _)))
           have q487 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q228 _ q486) (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ q228 q13
             (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q130 q88 q275 q13 q136))
           have q491 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q492 := HeckeWeil.Money.payRight _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q491)
           have q493 := HeckeWeil.Money.payRight _ _ _ q235 _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q492)
           have q494 := HeckeWeil.Money.payRight _ _ _ q234 _
             (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 q133 _ q222 _
             (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 _ _ q132 _
             (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 _)))
           let q495 := q212 + (q213 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
           have q496 := HeckeWeil.Money.payLeft _ _ _ (q495 + q243) _ q494
           have q502 := fun (q497 : 0 < q10) (q498 : 0 ≤ q9) => have q501 := (fun (q499 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q499 q498) q497 :);
             (HeckeWeil.Money.refuteLe _ _ q501 :)
           let q506 := HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283100603380 (Real.log 1) + q132
           have q507 := HeckeWeil.Money.payRight _ _ _ q506 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q209 _ q35 q36 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413897027584 _ q302 q39 q36
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413911224320 603862366078962029754396871351556413897027584 q36)))
           let q508 := q495 + q293
           have q509 := HeckeWeil.Money.payLeft _ _ _ q508 _ (HeckeWeil.Money.payRight _ _ _ q234 _ q507)
           have q511 := HeckeWeil.Money.payRight _ _ _ q506 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413904125952 q40 _ q35 q36 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q37 q302 q39 q36
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 603862366078962029754396871351556413904125952 q36)))
           let q512 := q299 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 77294382858107139808562799532999220979742318592 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q513 := HeckeWeil.Money.payLeft _ _ _ q508 _ (HeckeWeil.Money.payRight _ _ _ q512 _ q511)
           have q514 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q513 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 _ _ q508 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q512 _ _ _
             (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q299 q233 _ _ (HeckeWeil.Money.payLeft _ _ _ q116 _ q305))))
           let q515 := q506 + q303
           have q516 := HeckeWeil.Money.payLeaf 14196736 77294382858107139808562799532999220979728121856 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q517 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q516
           have q518 := HeckeWeil.Money.payLeft _ _ _ q515 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q517)
           let q519 := q234 + q515 + q508
           have q520 := HeckeWeil.Money.payScale 603862366078962029754396871351556413904125952 128 q519 (q233 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 77294382858107139808562799532999220979742318592 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) + q515 + q508) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q508 _ q518)
           have q521 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q514 (HeckeWeil.Money.payNeg _ _ _ _ q520)
           let q522 := q506 + q41
           have q523 := HeckeWeil.Money.payScale 1774592 340282366920938463463374607431768211456 (q512 + q522 + q508) q519 q315 q521
           have q524 := HeckeWeil.Money.payLeft _ _ _ q508 _ (@HeckeWeil.Money.payLeft 1774592 q512 _ q522 q18 (@HeckeWeil.Money.payLeft 1774592 q299 q28 _ q18 (@HeckeWeil.Money.payRight 1774592 q116 _ _ q18
             (HeckeWeil.Money.payLeaf 0 1774592 q18))))
           have q529 := fun (q525 : 0 < q19) => have q528 := (fun (q526 : q18 ≤ 0) => have q527 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q18) q526 :); (HeckeWeil.Money.absurdLe _ _ q527 q525 :) :);
             (HeckeWeil.Money.refuteLe _ _ q528 :)
           have q532 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690
             (Real.log 1)
           have q533 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payLeft _ _ _ q132 _ q532)
           let q534 := q28 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 77294382858107139808562799532999220979742318592 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q535 := HeckeWeil.Money.payLeft _ _ _ q508 _ (HeckeWeil.Money.payRight _ _ _ q534 _ q533)
           have q536 := HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979742318592 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q537 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q536
           have q538 := HeckeWeil.Money.payLeft _ _ _ q314 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q537)
           let q539 := q320 + q314
           have q540 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 1 (q534 + q314 + q508) (q539 + q508)
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q508 _ q538)
           have q541 := HeckeWeil.Money.payLeft _ _ _ q293 _
             (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _ q274 q212 _
             (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _ _ q213 _
             (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _)))
           have q542 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q540 (HeckeWeil.Money.payRight _ _ _ q539 _ q541)
           have q548 := fun (q543 : q444 < q31) (q544 : 0 < q30) => have q547 := (fun (q545 : q30 ≤ q359) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q30 q31 (HeckeWeil.Money.Bridge.right q30) _ q359 q444
             (@HeckeWeil.Money.Bridge.dyadic _ q331 q399 (@HeckeWeil.Money.Bridge.right q331) 1) q544 q545) q543 :); (HeckeWeil.Money.refuteLe _ _ q547 :)
           let q553 := q212 + q24
           have q554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q83
           have q555 := HeckeWeil.Money.payRight _ _ _ q553 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q554)
           let q556 := q553 + q16
           let q557 := q325 + q556
           have q558 := HeckeWeil.Money.payScale 1733 4096 q557 (q325 + (q553 + q293)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q325 _ q555)
           have q559 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621294394874 32965126 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q559
           have q561 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q560)
           have q562 := HeckeWeil.Money.payScale 1733 19022 q557 (q43 + q556) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q556 _ q561)
           have q568 := fun (q442 : q403 = q404 → q187 = q10 → 0 < q19 → q18 ≤ q187 → 0 < q10) (q443 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 340282366920938463463374607431768211456 q315 ≤ q18 → q11 ≤ q36 → Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → q11 = Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + q13 → q38 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q36 → q22 = q397 → q398 ≤ q22 → q399 = q400 → q31 = q401 → Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13 → HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q25 = q402 → q444 < q31)
             (q445 : q332 = q332 → q30 < q332 → q8 ≤ q21 → q359 < q30 → q30 ≤ q338) (q446 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
             (q447 : q10 ≤ q18) (q448 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q449 : q22 = q397) (q450 : q398 ≤ q22) (q451 : q399 = q400) (q452 : q31 = q401) (q453 : 0 < q30) (q454 : q18 ≤ q187) (q455 : q187 = q10)
             (q456 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13) (q457 : HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q458 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q459 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0)) (q460 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q461 : Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q462 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q463 : Real.log 1 = 0) (q464 : 0 ≤ q9) (q465 : q8 ≤ q21) (q466 : q30 < q332) (q467 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (q468 : HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
             (q469 : q25 = q402) (q470 : q403 = q404) (q471 : q332 = q332) => have q473 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ q54 _ (@HeckeWeil.Money.payLe 1774592 _ _ q54 q25 q402
             (HeckeWeil.Money.payRight _ _ _ q43 _ q27) q55 (@HeckeWeil.Money.weakenEq q25 q402 q469)) (@HeckeWeil.Money.payLe 603862366078962029754396871351556413897027584 q54 q64 _ _ _ q65 q69 (@HeckeWeil.Money.flipEq _ _ q468)))
             (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 603862366078962029754396871351556413897027584 _ q64 _ _ _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q68) (HeckeWeil.Money.payRight _ _ _ q63 _ q73)
             (@HeckeWeil.Money.flipEq _ _ q467)) (@HeckeWeil.Money.payLe 603862366078962029754396871351556413889929216 _ _ _ _ _ (@HeckeWeil.Money.payZero 603862366078962029754396871351556413889929216 _) (HeckeWeil.Money.payLeft _ _ _
             (q47 + q76) _ q75) (@HeckeWeil.Money.flipEq _ _ q463))) :); have q476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1774592 _ q89 q134 q22 (@HeckeWeil.Money.payLeft 1774592 _ q86 q88 q22
             (@HeckeWeil.Money.payRight 1774592 q274 q24 q85 q22 q327))) q475 (HeckeWeil.Money.weakenEq _ _ q449) :); have q567 := (fun (q472 : 0 < q19) => have q483 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q478
             (HeckeWeil.Money.payPlus _ _ _ _ _ _ q479 q482) (@HeckeWeil.Money.weakenEq q38 _ (@HeckeWeil.Money.DB.mulLogP _ q18 q472)) :); have q484 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1774592 _ _ _ q401 q31 q115
             (HeckeWeil.Money.payLeft _ _ _ q89 _ q120) (@HeckeWeil.Money.flipEq q31 q401 q452)) (HeckeWeil.Money.stepLL _ _ _ q476 q483) :); have q485 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _
             (@HeckeWeil.Money.payLe 7098368 _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q79) q96 (@HeckeWeil.Money.weakenEq _ _ q461)) (@HeckeWeil.Money.payLe 7098368 _ q90 _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q95)
             (HeckeWeil.Money.payPlus _ _ _ _ _ _ q102 q105) (@HeckeWeil.Money.weakenEq _ _ q460))) q484 :); have q488 := (HeckeWeil.Money.DB.mulLogP _ _ (q442 q470 q455 q472 q454) :); have q489 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q487
             (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ q215 q228 q11 (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q130 q169 q214 q11 q141)) (HeckeWeil.Money.flipEq _ _ q488) :);
             have q490 := (HeckeWeil.Money.stepLT _ _ _ q489
             (@HeckeWeil.Money.payLt 871122859317602466466238995025326621317120000000000000000000000000000000000000000000000000000000000087112285931760246646623899502532662132735 _ q227 _ _ _ q229 q236 q462) :);
             have q503 := (HeckeWeil.Money.protectCut _ q502 (q442 q470 q455 q472 q454) q464 :); have q504 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q143 _ _ _ (HeckeWeil.Money.Bridge.right 1) q503 q448 :);
             have q505 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 603862366078962029754396871351556413897027584 _ _ _ _ q13 q238 q240 q456) (HeckeWeil.Money.payLt _ _ _ _ _ _ q493 q496 q504) :);
             have q510 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ _ q11
             (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q293 q243 q495 q11 q289)) q509 (@HeckeWeil.Money.Bridge.cmpLe _ q10 q11 (HeckeWeil.Money.Bridge.right q10) _ q18 q36 (HeckeWeil.Money.Bridge.right q18)
             (q442 q470 q455 q472 q454) q447) :); have q530 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q18) 128 (HeckeWeil.Money.protectCut _ q529 q472) :); have q531 := (HeckeWeil.Money.stepLL _ _ _ q510
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q523 q524 q530) :); have q549 := (q443 q446 q530 (@HeckeWeil.Money.Bridge.cmpLe _ q10 q11 (HeckeWeil.Money.Bridge.right q10) _ q18 q36 (HeckeWeil.Money.Bridge.right q18)
             (q442 q470 q455 q472 q454) q447) q504 q488 (HeckeWeil.Money.DB.mulLogP _ _ q472) q449 q450 q451 q452 q456 q457 q458 q459 q460 q461 q462 q463 q467 q468 q469 :); have q550 := (q445 q471 q466 q465
             (HeckeWeil.Money.protectCut _ q548 q549 q453) :); have q551 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q30) _ q338 _ (@HeckeWeil.Money.Bridge.dyadic _ q21 q22
             (@HeckeWeil.Money.Bridge.right q21) 1) q453 q550 :); have q552 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q321) q329 q551 :); have q563 := (HeckeWeil.Money.stepLL _ _ _ q552
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q558 q562 q457) :); have q564 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q535 q542 q446) q563 :); have q565 := (HeckeWeil.Money.stepTT _ _ _
             (HeckeWeil.Money.stepTT _ _ _ q490 q505) (HeckeWeil.Money.stepLT _ _ _ q531 q564) :); have q566 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q473 q485) q565 :); (HeckeWeil.Money.crash _ q566 :) :);
             (HeckeWeil.Money.refuteLt _ _ q567 :)
           let q574 := HeckeWeil.Money.scale 0 q19
           let q575 := HeckeWeil.Money.scale 100 q10 + HeckeWeil.Money.scale 100 q187
           let q576 := q404 + q574 + q575
           have q577 := HeckeWeil.Money.payScale 1 1 q576 (q404 + q403 + q575) q19 (@HeckeWeil.Money.payLeft 1 _ _ _ q19 (@HeckeWeil.Money.payRight 1 _ q403 q404 q19 (@HeckeWeil.Money.payLeaf 0 1 q19)))
           have q578 := HeckeWeil.Money.payScale 1 100 q576 (HeckeWeil.Money.scale 200 q18 + q574 + q575) q18 (@HeckeWeil.Money.payLeft 100 _ _ q575 q18 (@HeckeWeil.Money.payLeft 100 q404 _ q574 q18 (@HeckeWeil.Money.payLeaf 100 100 q18)))
           have q580 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q10) _ (HeckeWeil.Money.payLeaf 0 100 q187)
           have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q18 + q574) _ q580
           have q582 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q187) _ (HeckeWeil.Money.payLeaf 100 100 q10)
           have q583 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q18 + q574) _ q582
           have q585 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q18 + q574 + (HeckeWeil.Money.scale 200 q10 + HeckeWeil.Money.scale 0 q187))
           have q586 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q18) _ (HeckeWeil.Money.payLeaf 0 1 q19)
           have q587 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q10 + HeckeWeil.Money.scale 0 q187) _ q586
           have q593 := fun (q569 : q403 = q404) (q570 : q187 = q10) (q571 : 0 < q19) (q572 : q18 ≤ q187) => have q579 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q577 q578 (HeckeWeil.Money.weakenEq _ _ q569) :);
             have q584 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q581 q583 (HeckeWeil.Money.weakenEq _ _ q570) :); have q588 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q18
             (@HeckeWeil.Money.payLeft 100 q404 _ q403 q18 (@HeckeWeil.Money.payLeaf 100 100 q18))) (@HeckeWeil.Money.payRight 100 _ q575 _ q187 q580) q572 :); have q592 := (fun (q573 : q10 ≤ 0) => have q589 := (HeckeWeil.Money.stepLL _ _ _
             (@HeckeWeil.Money.payLe 100 _ _ _ q10 _ (@HeckeWeil.Money.payRight 100 _ _ _ q10 q582) (@HeckeWeil.Money.payZero 100 _) q573) q588 :); have q590 := (HeckeWeil.Money.stepTL _ _ _
             (HeckeWeil.Money.payLt _ _ _ _ _ _ q585 q587 q571) q589 :); have q591 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q579 q584) q590 :); (HeckeWeil.Money.crash _ q591 :) :); (HeckeWeil.Money.refuteLe _ _ q592 :)
           let q616 := HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 q13
           let q617 := q616 + HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           let q618 := q168 + q617
           let q619 := q618 + (HeckeWeil.Money.scale 49688576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           let q620 := q50 + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           let q621 := HeckeWeil.Money.scale 3549184 q22
           let q622 := q621 + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q623 := HeckeWeil.Money.payLeft _ _ _ q622 _ (HeckeWeil.Money.payLeaf 0 3549184 q25)
           have q624 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q620 _ q623)
           let q625 := HeckeWeil.Money.scale 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1 + HeckeWeil.Money.scale 3549184 q18
           let q626 := HeckeWeil.Money.scale 3549184 q399
           let q627 := q132 + (HeckeWeil.Money.scale 3549184 q34 + q626)
           let q628 := HeckeWeil.Money.scale 3549184 q398
           let q629 := q628 + q302
           let q630 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + q629
           let q631 := q627 + q630
           let q632 := q625 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) + q631
           let q633 := q45 + q622
           have q634 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 14196736 14196736 q38)
           have q635 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q634)
           let q636 := HeckeWeil.Money.scale 28393472 q38
           let q637 := q636 + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q633
           let q638 := q637 + q619
           let q639 := q632 + q638
           have q640 := HeckeWeil.Money.payScale 3549184 4 (q632 + (q620 + q633 + q619)) q639 q38 (HeckeWeil.Money.payRight _ _ _ q632 _ q635)
           have q642 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
           have q643 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 q18) _ q642
           have q644 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) _ q643
           have q645 := HeckeWeil.Money.payLeft _ _ _ q638 _ (HeckeWeil.Money.payLeft _ _ _ q631 _ q644)
           let q646 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904 1 + HeckeWeil.Money.scale 3549184 q18
           let q647 := q646 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) + q631
           let q648 := q647 + q638
           have q649 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827794055168 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q648 q639 1 q645
           have q650 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
           have q651 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 (Real.log 1)) _ q650
           have q652 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q651)
           have q653 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827794055168 1 q648 (q646 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655588110336
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) + q631 + q638) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q638 _ q652)
           have q655 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 49688576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 q617 _ q168 _
             (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 _ _ q616 _ (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168 _)))
           have q656 := HeckeWeil.Money.payRight _ _ _ q647 _ (HeckeWeil.Money.payRight _ _ _ q637 _ q655)
           have q658 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 1207724732157924059508793742703112827776309248
             (Real.log 1)
           have q659 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q658
           have q660 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q659
           have q661 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q660)
           let q662 := q168 + (q616 + HeckeWeil.Money.scale 2415449464315848119017587485406225655588110336 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
           let q663 := q662 + (HeckeWeil.Money.scale 49688576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           have q664 := HeckeWeil.Money.payLeft _ _ _ (q637 + q663) _ q661
           have q666 := HeckeWeil.Money.payLeaf 0 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           have q667 := HeckeWeil.Money.payLeft _ _ _ q633 _ (HeckeWeil.Money.payRight _ _ _ q636 _ q666)
           let q668 := q646 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110637554134
             (Real.log 1))) + q631
           have q669 := HeckeWeil.Money.payRight _ _ _ q668 _ (HeckeWeil.Money.payLeft _ _ _ q663 _ q667)
           let q670 := q636 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           let q671 := q670 + q633
           have q672 := HeckeWeil.Money.payLeaf 49688576 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
           have q673 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q672
           have q674 := HeckeWeil.Money.payRight _ _ _ q671 _ (HeckeWeil.Money.payRight _ _ _ q662 _ q673)
           let q675 := q671 + (q662 + (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0)))))
           let q676 := q668 + q675
           have q677 := HeckeWeil.Money.payScale 14196736 1 (q668 + (q671 + q663)) q676 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q668 _ q674)
           have q678 := HeckeWeil.Money.payLeaf 14196736 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
           have q679 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q678
           have q680 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q679
           have q681 := HeckeWeil.Money.payRight _ _ _ q671 _ (HeckeWeil.Money.payRight _ _ _ q662 _ q680)
           have q682 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q677 (HeckeWeil.Money.payRight _ _ _ q668 _ q681)
           have q686 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000 28393472 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q687 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110637554134
             (Real.log 1)) _ q686
           have q688 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q687
           have q689 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q688)
           have q690 := HeckeWeil.Money.payScale 14196736 2 q676 (q646 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242683113472
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110637554134
             (Real.log 1))) + q631 + q675) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q675 _ q689)
           have q691 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110637554134 14196736 (Real.log 1)
           have q692 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242683113472 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q691
           have q693 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q692
           have q694 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q693)
           have q695 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q690 (HeckeWeil.Money.payLeft _ _ _ q675 _ q694)
           let q697 := q646 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242683113472
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110651750870
             (Real.log 1)))
           have q698 := HeckeWeil.Money.payRight _ _ _ q697 _ (@HeckeWeil.Money.payRight 3549184 _ q630 q627 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q629 _ (@HeckeWeil.Money.payLeaf 0 3549184 _)))
           have q699 := HeckeWeil.Money.payLeaf 63885312 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
           have q700 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q699
           have q701 := HeckeWeil.Money.payRight _ _ _ q671 _ (HeckeWeil.Money.payRight _ _ _ q662 _ q700)
           let q702 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + q629
           let q703 := q627 + q702
           let q704 := q697 + q703
           let q705 := q662 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           let q706 := q671 + q705
           let q707 := q704 + q706
           have q708 := HeckeWeil.Money.payScale 3549184 10 (q704 + q675) q707 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q704 _ q701)
           have q709 := HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
           have q710 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q709
           have q711 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q710
           have q712 := HeckeWeil.Money.payRight _ _ _ q671 _ (HeckeWeil.Money.payRight _ _ _ q662 _ q711)
           have q713 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q708 (HeckeWeil.Money.payRight _ _ _ q704 _ q712)
           have q715 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242683113472 74532864 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q716 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110651750870
             (Real.log 1)) _ q715
           have q717 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q716
           have q718 := HeckeWeil.Money.payLeft _ _ _ q703 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q717)
           have q719 := HeckeWeil.Money.payScale 3549184 21 q707 (q646 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110651750870
             (Real.log 1))) + q703 + q706) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q706 _ q718)
           have q720 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110651750870 3549184 (Real.log 1)
           have q721 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q720
           have q722 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q721
           have q723 := HeckeWeil.Money.payLeft _ _ _ q703 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q722)
           have q724 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q719 (HeckeWeil.Money.payLeft _ _ _ q706 _ q723)
           have q727 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904 1) _ (HeckeWeil.Money.payLeaf 0 3549184 q18)
           have q728 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1))) _ q727
           have q729 := HeckeWeil.Money.payLeft _ _ _ (q132 + (q107 + q626) + q702) _ q728
           have q730 := HeckeWeil.Money.payLeft _ _ _ q702 _ (@HeckeWeil.Money.payRight 3549184 _ _ q132 q34 (@HeckeWeil.Money.payLeft 3549184 q107 _ q626 q34 (@HeckeWeil.Money.payLeaf 0 3549184 q34)))
           have q731 := HeckeWeil.Money.payRight _ _ _ (q646 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1)))) _ q730
           have q732 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q706 _ q729) (HeckeWeil.Money.payLeft _ _ _ q706 _ q731)
           let q733 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904 1 + q116
           let q734 := q733 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1)))
           have q735 := HeckeWeil.Money.payLeft _ _ _ (q107 + q626) _ (HeckeWeil.Money.payLeaf 3549184 3549184 q31)
           have q736 := HeckeWeil.Money.payRight _ _ _ q734 _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q735)
           let q738 := HeckeWeil.Money.scale 7098368 q31
           have q739 := HeckeWeil.Money.payRight _ _ _ q738 _ (@HeckeWeil.Money.payRight 3549184 _ q626 q107 q399 (@HeckeWeil.Money.payLeaf 0 3549184 q399))
           have q740 := HeckeWeil.Money.payRight _ _ _ q734 _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q739)
           let q741 := HeckeWeil.Money.scale 0 q399
           let q742 := q738 + (q107 + q741)
           have q743 := HeckeWeil.Money.payLeaf 0 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
           have q744 := HeckeWeil.Money.payRight _ _ _ q742 _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q743)
           have q745 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q734 _ q744)
           have q746 := HeckeWeil.Money.payLeft _ _ _ q302 _ (HeckeWeil.Money.payLeaf 3549184 3549184 q398)
           have q747 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q746
           have q748 := HeckeWeil.Money.payRight _ _ _ q734 _ (HeckeWeil.Money.payRight _ _ _ q742 _ q747)
           have q749 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q745 (HeckeWeil.Money.payLeft _ _ _ q706 _ q748)
           have q751 := HeckeWeil.Money.payRight _ _ _ q670 _ (@HeckeWeil.Money.payRight 3549184 _ q622 q45 q22 (@HeckeWeil.Money.payLeft 3549184 q213 q621 _ q22 (@HeckeWeil.Money.payLeaf 0 3549184 q22)))
           let q752 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (HeckeWeil.Money.scale 7098368 q398 + q302)
           let q753 := q734 + (q742 + q752)
           have q754 := HeckeWeil.Money.payRight _ _ _ q753 _ (HeckeWeil.Money.payLeft _ _ _ q705 _ q751)
           have q755 := HeckeWeil.Money.payLeft _ _ _ (q213 + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 (Real.log
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 3549184 q25)
           have q756 := HeckeWeil.Money.payLeft _ _ _ q705 _ (HeckeWeil.Money.payRight _ _ _ q670 _ q755)
           have q757 := HeckeWeil.Money.payLeft _ _ _ q752 _ (@HeckeWeil.Money.payRight 3549184 _ _ q738 q34 (@HeckeWeil.Money.payLeft 3549184 q107 _ q741 q34 (@HeckeWeil.Money.payLeaf 0 3549184 q34)))
           let q758 := HeckeWeil.Money.scale 3549184 q25
           let q759 := q758 + (q213 + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))))
           have q760 := HeckeWeil.Money.payLeft _ _ _ (q670 + q759 + q705) _ (HeckeWeil.Money.payRight _ _ _ q734 _ q757)
           have q761 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q753 _ q756) q760
           let q765 := HeckeWeil.Money.scale 3549184 q34 + q741
           let q766 := q738 + q765
           let q767 := q734 + (q766 + q752)
           have q768 := HeckeWeil.Money.payRight _ _ _ q767 _ (@HeckeWeil.Money.payLeft 14196736 _ _ q705 q38 (@HeckeWeil.Money.payLeft 14196736 _ q670 q759 q38 (@HeckeWeil.Money.payLeft 14196736 q50 q636 _ q38
             (HeckeWeil.Money.payLeaf 14196736 14196736 q38))))
           have q769 := HeckeWeil.Money.payRight _ _ _ q767 _ (@HeckeWeil.Money.payLeft 14196736 _ _ q705 _ (@HeckeWeil.Money.payLeft 14196736 _ q620 q759 _ (@HeckeWeil.Money.payRight 14196736 _ _ q50 _ q666)))
           have q770 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904 14196736 q36
           have q771 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 q398) _ q770
           have q772 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q771
           have q773 := HeckeWeil.Money.payRight _ _ _ q734 _ (HeckeWeil.Money.payRight _ _ _ q766 _ q772)
           let q774 := q620 + q759
           have q775 := HeckeWeil.Money.payLeft _ _ _ (q774 + q705) _ q773
           have q777 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718 1207724732157924059508793742703112827794055168
             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q778 := HeckeWeil.Money.payRight _ _ _ q758 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q777)
           let q779 := q129 + HeckeWeil.Money.scale 2415449464315848119017587485406225655588110336 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           have q780 := HeckeWeil.Money.payLeft _ _ _ (q168 + q779 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))))) _ (HeckeWeil.Money.payRight _ _ _ q620 _ q778)
           let q781 := HeckeWeil.Money.scale 1207724732157924059508793742703112827822448640 q36
           let q782 := q766 + (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (HeckeWeil.Money.scale 7098368 q398 + q781))
           let q783 := q734 + q782
           have q784 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 q779 _ q168 q13
             (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827794055168 q129 q616 _ q13 (@HeckeWeil.Money.payLeaf 0 1207724732157924059508793742703112827794055168 q13)))
           have q785 := HeckeWeil.Money.payRight _ _ _ q783 _ (HeckeWeil.Money.payRight _ _ _ q774 _ q784)
           have q786 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q783 _ q780) q785
           let q787 := q620 + (q758 + (q213 + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q788 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827794055168 q168 _ q779 q11
             (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168 q11))
           have q789 := HeckeWeil.Money.payRight _ _ _ q783 _ (HeckeWeil.Money.payRight _ _ _ q787 _ q788)
           have q791 := HeckeWeil.Money.payLeaf 102926336 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q792 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1)) _ q791
           have q793 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q792
           have q794 := HeckeWeil.Money.payLeft _ _ _ q782 _ (HeckeWeil.Money.payRight _ _ _ q733 _ q793)
           let q795 := HeckeWeil.Money.scale 2415449464315848119017587485406225655588110336 q11
           let q796 := q787 + (q795 + q779 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184
             (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))))
           let q797 := q733 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 102926336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1))) + q782 + q796
           have q798 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242634240000000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472 10000 q797 (q783 + q796) (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q796 _ q794)
           have q799 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1
           have q800 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 102926336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054 (Real.log 1))) _
             (HeckeWeil.Money.payLeft _ _ _ q116 _ q799)
           have q801 := HeckeWeil.Money.payLeft _ _ _ q796 _ (HeckeWeil.Money.payLeft _ _ _ q782 _ q800)
           let q802 := HeckeWeil.Money.scale 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + q116
           let q803 := q802 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 102926336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054 (Real.log 1)))
           let q804 := q803 + q782
           have q805 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242634240000000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472 6932 q797 (q804 + q796) 1 q801
           have q806 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 _ q779 q795 _
             (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 _ _ q129 _ (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168 _)))
           have q807 := HeckeWeil.Money.payRight _ _ _ q804 _ (HeckeWeil.Money.payRight _ _ _ q787 _ q806)
           have q808 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 _ q617 q795 q13
             (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827794055168 q129 q616 _ q13 (@HeckeWeil.Money.payLeaf 0 1207724732157924059508793742703112827794055168 q13)))
           have q809 := HeckeWeil.Money.payRight _ _ _ q804 _ (HeckeWeil.Money.payRight _ _ _ q787 _ q808)
           have q810 := HeckeWeil.Money.payLeft _ _ _ q781 _ (HeckeWeil.Money.payLeaf 3549184 3549184 q398)
           have q811 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q810
           have q812 := HeckeWeil.Money.payRight _ _ _ q803 _ (HeckeWeil.Money.payRight _ _ _ q766 _ q811)
           let q813 := q795 + q617 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           have q814 := HeckeWeil.Money.payLeft _ _ _ (q787 + q813) _ q812
           have q815 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718 (Real.log
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 3549184 q22)
           have q816 := HeckeWeil.Money.payRight _ _ _ q620 _ (HeckeWeil.Money.payRight _ _ _ q758 _ q815)
           let q817 := q766 + (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (q628 + q781))
           let q818 := q803 + q817
           have q819 := HeckeWeil.Money.payRight _ _ _ q818 _ (HeckeWeil.Money.payLeft _ _ _ q813 _ q816)
           have q823 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q824 := HeckeWeil.Money.payRight _ _ _ q758 _ (HeckeWeil.Money.payRight _ _ _ q621 _ q823)
           have q825 := HeckeWeil.Money.payLeft _ _ _ q813 _ (HeckeWeil.Money.payRight _ _ _ q620 _ q824)
           have q826 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718
             (Real.log 1)
           have q827 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102926336 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q826
           have q828 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q827
           have q829 := HeckeWeil.Money.payLeft _ _ _ q817 _ (HeckeWeil.Money.payRight _ _ _ q802 _ q828)
           let q830 := q620 + (q758 + (q621 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q831 := HeckeWeil.Money.payLeft _ _ _ (q830 + q813) _ q829
           have q833 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168 q11
           have q834 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q617 _ q833)
           let q835 := q802 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 102926336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772 (Real.log 1)))
           have q836 := HeckeWeil.Money.payRight _ _ _ (q835 + q817) _ (HeckeWeil.Money.payRight _ _ _ q830 _ q834)
           have q837 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _
             (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 q781 _ q628 q36 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827822448640 1207724732157924059508793742703112827794055168 q36))
           have q838 := HeckeWeil.Money.payRight _ _ _ q835 _ (HeckeWeil.Money.payRight _ _ _ q766 _ q837)
           let q839 := q618 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           let q840 := q830 + q839
           have q842 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _
             (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808251904 q302 _ q628 q36 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904 1207724732157924059508793742703112827808251904 q36))
           let q843 := HeckeWeil.Money.scale 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1 + q116 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772 (Real.log 1)))
           have q844 := HeckeWeil.Money.payRight _ _ _ q843 _ (HeckeWeil.Money.payRight _ _ _ q766 _ q842)
           let q845 := q766 + (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (q628 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q36))
           have q846 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1207724732157924059508793742703112827808251904 1
           have q847 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772 (Real.log 1))) _
             (HeckeWeil.Money.payLeft _ _ _ q116 _ q846)
           have q848 := HeckeWeil.Money.payLeft _ _ _ q840 _ (HeckeWeil.Money.payLeft _ _ _ q845 _ q847)
           have q849 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q840 _ q844) q848
           have q850 := HeckeWeil.Money.payLeaf 102926336 154588765716214279617125599065998441959456243712 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q851 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772
             (Real.log 1)) _ q850
           have q852 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q851
           have q853 := HeckeWeil.Money.payLeft _ _ _ q845 _ (HeckeWeil.Money.payRight _ _ _ q802 _ q852)
           let q854 := q835 + q845 + q840
           have q855 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808251904 128 q854 (q802 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772
             (Real.log 1))) + q845 + q840) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q840 _ q853)
           have q856 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q849 (HeckeWeil.Money.payNeg _ _ _ _ q855)
           let q857 := q766 + q630
           have q858 := HeckeWeil.Money.payScale 3549184 340282366920938463463374607431768211456 (q843 + q857 + q840) q854 q315 q856
           have q859 := HeckeWeil.Money.payLeft _ _ _ q840 _ (@HeckeWeil.Money.payLeft 3549184 q843 _ q857 q18 (@HeckeWeil.Money.payLeft 3549184 _ q625 _ q18 (@HeckeWeil.Money.payRight 3549184 q116 _ _ q18
             (HeckeWeil.Money.payLeaf 0 3549184 q18))))
           have q861 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)
           have q862 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q861
           have q863 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q862
           have q864 := HeckeWeil.Money.payLeft _ _ _ q857 _ (HeckeWeil.Money.payRight _ _ _ q625 _ q863)
           have q865 := HeckeWeil.Money.payLeaf 154588765716214279617125599065998441959559170048 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q866 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)) _ q865
           have q867 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q866
           have q868 := HeckeWeil.Money.payLeft _ _ _ q857 _ (HeckeWeil.Money.payRight _ _ _ q625 _ q867)
           let q869 := q625 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242420414934
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)))
           let q870 := q869 + q857
           have q871 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 1
             (q625 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) + q857 + q840) (q870 + q840) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q840 _ q868)
           have q872 := HeckeWeil.Money.payRight _ _ _ q620 _
             (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 _ q622 q758 _
             (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 _ _ q621 _
             (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 _)))
           have q873 := HeckeWeil.Money.payRight _ _ _ q870 _ (HeckeWeil.Money.payLeft _ _ _ q839 _ q872)
           let q875 := q620 + (q758 + q622)
           let q876 := q875 + q839
           have q877 := HeckeWeil.Money.payLeft _ _ _ q876 _ (@HeckeWeil.Money.payRight 3549184 _ q857 q869 q31 (@HeckeWeil.Money.payLeft 3549184 _ q766 q630 q31 (@HeckeWeil.Money.payLeft 3549184 q132 q738 q765 q31
             (HeckeWeil.Money.payLeaf 3549184 3549184 q31))))
           have q878 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242420414934 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q879 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)) _ q878
           have q880 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q879
           let q881 := q132 + q765 + q630
           have q882 := HeckeWeil.Money.payLeft _ _ _ q881 _ (HeckeWeil.Money.payRight _ _ _ q625 _ q880)
           let q883 := q625 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242423964118
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)))
           have q884 := HeckeWeil.Money.payScale 3549184 1 (q869 + q881 + q876) (q883 + q881 + q876) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q876 _ q882)
           have q885 := HeckeWeil.Money.payLeft _ _ _ q630 _ (@HeckeWeil.Money.payRight 3549184 q765 _ q132 q399 (@HeckeWeil.Money.payRight 3549184 q741 q626 _ q399 (@HeckeWeil.Money.payLeaf 0 3549184 q399)))
           have q886 := HeckeWeil.Money.payLeft _ _ _ q876 _ (HeckeWeil.Money.payRight _ _ _ q883 _ q885)
           have q888 := HeckeWeil.Money.payLeaf 49688576 49688576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
           have q889 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q888
           have q890 := HeckeWeil.Money.payRight _ _ _ q875 _ (HeckeWeil.Money.payRight _ _ _ q618 _ q889)
           let q891 := q883 + q631
           let q892 := q875 + q619
           let q893 := q891 + q892
           have q894 := HeckeWeil.Money.payScale 12131 4096 q893 (q891 + q876) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q891 _ q890)
           have q895 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242423964118 230755882 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q896 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)) _ q895
           have q897 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q896
           have q898 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payRight _ _ _ q625 _ q897)
           have q899 := HeckeWeil.Money.payScale 12131 19022 q893 (q632 + q892) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q892 _ q898)
           have q904 := fun (q594 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
             (q595 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q315 ≤ q18) (q596 : q11 ≤ q36) (q597 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q598 : q11 = Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + q13) (q599 : q38 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q36) (q600 : q22 = q397) (q601 : q398 ≤ q22) (q602 : q399 = q400) (q603 : q31 = q401) (q604 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13) (q605 : HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q606 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q607 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0)) (q608 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q609 : Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q610 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q611 : Real.log 1 = 0) (q612 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (q613 : HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
             (q614 : q25 = q402) => have q641 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q632 _ q624) q640 (HeckeWeil.Money.weakenEq _ _ q614) :); have q654 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q649 q653
             (@HeckeWeil.Money.flipEq _ _ q613) :); have q657 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q638 _ q652) q656 (@HeckeWeil.Money.flipEq _ _ q612) :); have q665 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (@HeckeWeil.Money.payZero 1207724732157924059508793742703112827776309248 _) q664 (HeckeWeil.Money.flipEq _ _ q611) :); have q683 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q669 q682 (@HeckeWeil.Money.weakenEq _ _ q609) :);
             have q684 := (HeckeWeil.Money.stepLL _ _ _ q657 (HeckeWeil.Money.stepLL _ _ _ q665 q683) :); have q685 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q641 q654) q684 :);
             have q696 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q668 _ q681) q695 (@HeckeWeil.Money.weakenEq _ _ q608) :); have q714 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (HeckeWeil.Money.payLeft _ _ _ q675 _ q698) q713 (@HeckeWeil.Money.weakenEq _ _ q607) :); have q725 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q704 _ q712) q724
             (@HeckeWeil.Money.weakenEq _ _ q606) :); have q726 := (HeckeWeil.Money.stepLL _ _ _ q696 (HeckeWeil.Money.stepLL _ _ _ q714 q725) :); have q737 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q732
             (HeckeWeil.Money.payLeft _ _ _ q706 _ q736) (HeckeWeil.Money.flipEq _ _ q603) :); have q750 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q706 _ q740) q749 (HeckeWeil.Money.weakenEq _ _ q602) :);
             have q762 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q754 q761 (HeckeWeil.Money.weakenEq _ _ q600) :); have q763 := (HeckeWeil.Money.stepLL _ _ _ q737 (HeckeWeil.Money.stepLL _ _ _ q750 q762) :);
             have q764 := (HeckeWeil.Money.stepLL _ _ _ q685 (HeckeWeil.Money.stepLL _ _ _ q726 q763) :); have q776 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q768 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q769 q775)
             (@HeckeWeil.Money.weakenEq q38 _ q599) :); have q790 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q786 q789 (@HeckeWeil.Money.flipEq q11 _ q598) :); have q820 := (HeckeWeil.Money.stepLL _ _ _
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q807 q809 q604) (HeckeWeil.Money.payLe _ _ _ _ _ _ q814 q819 q601) :); have q821 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q798 q805 q610) q820 :);
             have q822 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q776 q790) q821 :); have q832 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q818 _ q825) q831 q597 :);
             have q841 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q836 (HeckeWeil.Money.payLeft _ _ _ q840 _ q838) q596 :); have q860 := (HeckeWeil.Money.stepLL _ _ _ q841 (HeckeWeil.Money.payLe _ _ _ _ _ _ q858 q859 q595) :);
             have q874 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q840 _ q864) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q871 q873) q594 :); have q903 := (fun (q615 : q31 ≤ q444) =>
             have q887 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q877 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q884 q886) q615 :); have q900 := (HeckeWeil.Money.stepLL _ _ _ q887 (HeckeWeil.Money.payLe _ _ _ _ _ _ q894 q899 q605) :);
             have q901 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q832 q860) (HeckeWeil.Money.stepTL _ _ _ q874 q900) :); have q902 := (HeckeWeil.Money.stepLT _ _ _ q764 (HeckeWeil.Money.stepTT _ _ _ q822 q901) :);
             (HeckeWeil.Money.crash _ q902 :) :); (HeckeWeil.Money.refuteLe _ _ q903 :)
           have q916 := fun (q905 : q332 = q332) (q906 : q30 < q332) (q907 : q8 ≤ q21) (q908 : q359 < q30) => have q910 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q360 q332
             (@HeckeWeil.Money.payLeft 2 _ q350 _ q332 (@HeckeWeil.Money.payLeaf 0 2 q332))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q341 q344) (HeckeWeil.Money.weakenEq _ _ q905) :); have q911 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q347
             (@HeckeWeil.Money.payRight 2 _ _ _ q332 (@HeckeWeil.Money.payLeft 2 _ q350 _ q332 (@HeckeWeil.Money.payLeaf 0 2 q332))) q906 :); have q915 := (fun (q909 : q338 < q30) => have q912 := (HeckeWeil.Money.stepTT _ _ _
             (@HeckeWeil.Money.payLt 0 _ _ _ q359 q30 (@HeckeWeil.Money.payScale 1 2 _ _ q331 (@HeckeWeil.Money.payLeft 2 q360 q349 _ q331 q340)) (@HeckeWeil.Money.payRight 1 _ _ q360 q30 (HeckeWeil.Money.payRight _ _ _ q350 _ q356)) q908)
             (@HeckeWeil.Money.payLt 0 _ _ _ q338 q30 q362 q363 q909) :); have q913 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 2 _ _ _ q8 q21 (@HeckeWeil.Money.payLeft 2 q349 _ _ q8 q343) q352 q907) q912 :);
             have q914 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q910 q911) q913 :); (HeckeWeil.Money.crash _ q914 :) :); (HeckeWeil.Money.refuteLt _ _ q915 :)
           have q917 := HeckeWeil.Money.protectCut _ q568 (HeckeWeil.Money.protectCut _ q593) (HeckeWeil.Money.protectCut _ q904) (HeckeWeil.Money.protectCut _ q916)
           have q918 := HeckeWeil.Money.DB.logPosLe _ _ q125 (HeckeWeil.Money.weakenEq _ _ q124)
           have q919 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
           have q920 := HeckeWeil.Money.LogConst.splitLog 2097151 1 21 0 rfl
           have q921 := HeckeWeil.Money.LogConst.splitLog 199999999999999999999 24 10 2097151 rfl
           have q922 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q9)
           have q923 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
           have q931 := fun (q1 : ¬(C0 - -C0) * q2 + q8 ≤ q6 * X u) => have q384 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q383 q1) :); have q924 := (HeckeWeil.Money.protectCut _ q441 q917
             (HeckeWeil.Money.DB.mulLogP _ _ q219) (HeckeWeil.Money.protectCut _ q185 q203) q266 q202 q286 (HeckeWeil.Money.DB.mulLogP _ _ q126) q126 q918 (HeckeWeil.Money.DB.rpLog _ _ _ q199 q200) (@HeckeWeil.Money.DB.logPosLe _ q9
             (@Real.exp_pos _) q162) q919 q920 q921 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q922
             (HeckeWeil.Money.Translate.yes _ _ q390 q395) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le q2 _ q2 q21 (HeckeWeil.Money.NormLemma.rr q2) q389) low) q384 (@Real.log_exp _) q923
             (HeckeWeil.Money.DB.powLog q19 4) (HeckeWeil.Money.DB.mulScale 99 0 q18) (HeckeWeil.Money.NormLemma.rr q332) :); have q925 := (HeckeWeil.Money.protectCut _ q367 (HeckeWeil.Money.NormLemma.rr q332) q384
             (HeckeWeil.Money.Translate.yes _ _ q390 q395) q126 q924 :); have q926 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q30) _ q338 _ (@HeckeWeil.Money.Bridge.dyadic _ q21 q22
             (@HeckeWeil.Money.Bridge.right q21) 1) q126 q925 :); have q927 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q321) q329 q926 :); have q928 := (HeckeWeil.Money.stepLL _ _ _ q927
             (@HeckeWeil.Money.payLe 1733 _ q557 _ _ _ q558 q562 q919) :); have q929 := (HeckeWeil.Money.stepTL _ _ _ q297 (HeckeWeil.Money.stepLL _ _ _ q318 q928) :); have q930 := (HeckeWeil.Money.stepLT _ _ _
             (HeckeWeil.Money.stepLL _ _ _ q78 q207) (HeckeWeil.Money.stepTT _ _ _ q268 q929) :); (HeckeWeil.Money.crash _ q930 :)
           exact Classical.byContradiction q931))

end Activation.SceneV
end OAI.NumberTheory.ShaFiniteness
