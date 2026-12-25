-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Compile

/- Modified from ShaFiniteness.Activation.Beacon; see also credits in ShaFiniteness. -/

/-!
# Signal preservation under idle switch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open Jets

def baseFlag (N : ℕ) [NeZero N] (Z : c.Flag) :=
  c.P.route (permV d c.l) (c.work N Z)

lemma idle {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {s} {T} (h : SpecsV w J c.l s T) (zero : s.z = 0) (N) [NeZero N] (Z : c.Flag) :
    c.printFlag N T Z = c.baseFlag N Z := by
  apply (isometry_warp (c.P.act T)).injective
  rw [printFlag, warp_unwarp, baseFlag, show T = d.script.gates (permV d c.l)⁻¹ from
    funext (h.idle zero), ← BAction.route, ← c.P.route_mul, inv_mul_cancel, BAction.route_one]

lemma work_move (N : ℕ) [NeZero N] (Z : c.Flag) :
    dist Z (c.work N Z) ≤ √(scale c.q) / u.L := by
  rw [work, dist_comm, dist_cadd_left]
  have k := c.cap_depth N
  have h := dist_mono_left k.1 k.2
  rw [anchor_zero, dist_comm, ← size, dist_comm, ← size, size_anchor,
    abs_of_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Real.log (Nat.cast (Param.r u.base))
                       let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                       let q4 := HeckeWeil.Money.scale 1 q3
                       let q5 : ℝ := Nat.cast u.base.t
                       let q6 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                       let q7 := HeckeWeil.Money.scale 0 q2 + q4 + q6
                       have q8 := HeckeWeil.Money.payScale 1 100 q7 (HeckeWeil.Money.scale 100 q2 + q4 + q6) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                       have q9 := HeckeWeil.Money.payScale 1 1 q7 (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3 + q6) q3 (@HeckeWeil.Money.payLeft 1 _ _ q6 q3 (@HeckeWeil.Money.payRight 1 q4 _ _ q3
                         (@HeckeWeil.Money.payLeaf 1 1 q3)))
                       have q10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                       have q11 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q5 _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                       have q12 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                       have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q12
                       have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q13
                       have q15 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5) :)
                       have q16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)) _ q15
                       have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q16
                       have q18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q8 q9 q10) (HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q17 q11)
                       have q23 := fun (q19 : q3⁻¹ < 0) => have q22 := (fun (q20 : 0 ≤ q3) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q3 _ (@HeckeWeil.Money.DB.invSame q3) q20) q19 :); (HeckeWeil.Money.refuteLe _ _ q22 :)
                       have q24 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (@HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                         (@HeckeWeil.Money.NormLemma.ticomm q2 _))
                       have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q24
                       have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (@HeckeWeil.Money.NormLemma.ti1' _)
                       have q27 := HeckeWeil.Money.NormLemma.tr _ (1 * (q2 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q26
                       have q28 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q27
                       have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                       have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q30
                       have q32 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 200 (Real.log
                         (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                       have q34 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                       have q35 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                       have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5
                         (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                       have q37 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q35 q36) (Param.r_eq u.base)
                       have q38 := HeckeWeil.Money.DB.logPosLe _ _ q34 (HeckeWeil.Money.flipEq _ _ q37)
                       have q39 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ _ _ _ q16) (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ q4 q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q38
                       have q48 := fun (q40 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q41 : HeckeWeil.Money.scale 10000 (Real.log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q43 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                         (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q40 :);
                         have q44 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                         (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q41 :); have q47 := (fun (q42 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                         have q45 := (HeckeWeil.Money.stepTL _ _ _ q44 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q42) :);
                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q43 q45) :) :); (HeckeWeil.Money.refuteLe _ _ q47 :)
                       have q49 := HeckeWeil.Money.protectCut _ q48 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                       have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                       have q51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                       have q52 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q51
                       have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ q52 (@HeckeWeil.Money.NormLemma.ti1' _)
                       have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q53
                       have q55 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q54) (HeckeWeil.Money.NormLemma.rr q5)
                       have q56 := HeckeWeil.Money.Translate.yes _ _ q55 (Param.t_big u.base)
                       have q57 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q56
                       have q58 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                         (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                       have q59 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2 + q4) _ q13
                       have q60 := HeckeWeil.Money.payLt _ _ _ _ _ _ q58 q59 (HeckeWeil.Money.DB.mulPP _ _ q49 q57)
                       have q63 := fun (q1 : ¬0 ≤ 1 / L u) => have q29 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q28 q1) :); have q33 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q31 q32
                         (HeckeWeil.Money.protectCut _ q23 q29) :); have q61 := (HeckeWeil.Money.stepTT _ _ _ q33 (HeckeWeil.Money.stepLT _ _ _ q39 q60) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q18 q61) :)
                       exact Classical.byContradiction q63)), show rate c.Flag = _ from
      (rate_F _).trans c.vol, actSlot_width] at h
  exact h.trans (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 _
                     let q2 := scale c.q
                     let q3 := √q2
                     let q4 := Real.log (Nat.cast (Param.r u.base))
                     let q5 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                     let q6 := HeckeWeil.Money.scale 1 q5
                     let q7 : ℝ := Nat.cast u.base.t
                     let q8 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7))
                     let q9 := HeckeWeil.Money.scale 0 q4 + q6 + q8
                     have q10 := HeckeWeil.Money.payScale 1 100 q9 (HeckeWeil.Money.scale 100 q4 + q6 + q8) q4 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                     have q11 := HeckeWeil.Money.payScale 1 1 q9 (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q5 + q8) q5 (@HeckeWeil.Money.payLeft 1 _ _ q8 q5 (@HeckeWeil.Money.payRight 1 q6 _ _ q5
                       (@HeckeWeil.Money.payLeaf 1 1 q5)))
                     have q12 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q4)
                     have q13 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q7 _ (@HeckeWeil.Money.NormLemma.ticomm q7 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                     have q14 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7)
                     have q15 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7)) :) _ q14
                     have q16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q5) _ q15
                     have q17 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7) :)
                     have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7)) _ q17
                     have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q5) _ q18
                     have q20 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q10 q11 q12) (HeckeWeil.Money.payLe _ _ _ _ _ _ q16 q19 q13)
                     have q21 := HeckeWeil.Money.DB.rpPos _ q7 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                     have q22 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                     have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7
                       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q7)))
                     have q24 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q22 q23) (Param.r_eq u.base)
                     have q25 := HeckeWeil.Money.DB.logPosLe _ _ q21 (HeckeWeil.Money.flipEq _ _ q24)
                     have q26 := HeckeWeil.Money.payLe _ _ _ _ _ _ q19 (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeaf 0 100 q4))) q25
                     let q28 := q5⁻¹
                     have q32 := fun (q27 : q28 < 0) => have q31 := (fun (q29 : 0 ≤ q5) => have q30 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q5) q29 :); (HeckeWeil.Money.absurdLe _ _ q30 q27 :) :);
                       (HeckeWeil.Money.refuteLe _ _ q31 :)
                     let q34 := q3 * q28
                     have q39 := fun (q33 : q34 < 0) (q35 : 0 ≤ q3) => have q38 := (fun (q36 : 0 ≤ q28) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q35 q36) q33 :); (HeckeWeil.Money.refuteLe _ _ q38 :)
                     let q41 := HeckeWeil.Money.NormLemma.qp 0 9 * q2
                     let q42 := √q41
                     let q43 := q28 * q42
                     have q48 := fun (q40 : q43 ≤ 0) (q44 : q34 < q43) => have q47 := (fun (q45 : 0 ≤ q34) => HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.stepLT _ _ _ q45 q44) q40 :); (HeckeWeil.Money.refuteLe _ _ q47 :)
                     let q50 := Real.log q42
                     let q51 := Real.log q41
                     let q53 := Real.log q2
                     let q55 := Real.log q3
                     let q66 := HeckeWeil.Money.scale 40960000 q55
                     let q67 := Real.log q28
                     let q68 := HeckeWeil.Money.scale 40960000 q67
                     let q69 := HeckeWeil.Money.scale 20480000 q53 + q68
                     let q70 := q66 + q69
                     have q71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
                     have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1) _ q71
                     let q73 := Real.log q34
                     let q74 := HeckeWeil.Money.scale 40960000 q73
                     let q75 := HeckeWeil.Money.scale 20480000 q51
                     let q76 := q75 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
                     let q77 := q74 + q76
                     let q78 := HeckeWeil.Money.scale 40960000 q50
                     let q79 := Real.log q43
                     let q80 := HeckeWeil.Money.scale 40960000 q79
                     let q81 := q78 + q80
                     let q82 := q81 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
                     have q83 := HeckeWeil.Money.payLeft _ _ _ (q77 + q82) _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q72)
                     have q85 := HeckeWeil.Money.payLeft _ _ _ q82 _ (@HeckeWeil.Money.payRight 20480000 _ q76 q74 _ (@HeckeWeil.Money.payRight 20480000 _ _ q75 _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
                     have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + q70) _ q85
                     let q87 := q74 + (q75 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)))
                     have q88 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
                     have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q88
                     have q90 := HeckeWeil.Money.payRight _ _ _ q87 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q89)
                     let q91 := HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + q70
                     have q92 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q91 _ q90)
                     have q93 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q72)) q92
                     have q95 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                     have q96 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q95
                     have q97 := HeckeWeil.Money.payRight _ _ _ q87 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q96)
                     let q98 := HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + q70
                     let q99 := q87 + (q81 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
                     have q100 := HeckeWeil.Money.payScale 20480000 1 (q98 + (q87 + (q81 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))
                       (q98 + q99) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q98 _ q97)
                     have q101 := HeckeWeil.Money.payLeaf 471563480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have q102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q101
                     have q103 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1) _ q102
                     have q104 := HeckeWeil.Money.payLeft _ _ _ q99 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q103)
                     have q105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q88
                     have q106 := HeckeWeil.Money.payRight _ _ _ q87 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q105)
                     have q109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1))) _
                       (@HeckeWeil.Money.payRight 20480000 _ q69 q66 q53 (@HeckeWeil.Money.payLeft 20480000 _ _ q68 q53 (@HeckeWeil.Money.payLeaf 0 20480000 q53)))
                     let q110 := q81 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
                     let q111 := q87 + q110
                     let q112 := HeckeWeil.Money.scale 0 q53 + q68
                     have q113 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q55)
                     have q114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000
                       (Real.log 1))) _ q113
                     let q115 := HeckeWeil.Money.scale 81920000 q55
                     let q116 := HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + (q115 + q112)
                     have q117 := HeckeWeil.Money.payScale 20480000 2 (HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000
                       (Real.log 1)) + (q66 + q112) + q111) (q116 + q111) q55 (HeckeWeil.Money.payLeft _ _ _ q111 _ q114)
                     have q119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ (HeckeWeil.Money.payLeaf 0 20480000 q51)
                     have q120 := HeckeWeil.Money.payLeft _ _ _ q110 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q119)
                     have q121 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
                     have q122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q51) _ q121
                     have q123 := HeckeWeil.Money.payLeft _ _ _ q110 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q122)
                     have q124 := HeckeWeil.Money.payRight _ _ _ q115 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q68 q53 (@HeckeWeil.Money.payLeaf 0 20480000 q53))
                     have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000
                       (Real.log 1))) _ q124
                     let q126 := q74 + (HeckeWeil.Money.scale 0 q51 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)))
                     let q127 := q126 + q110
                     have q128 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q116 _ q123) (HeckeWeil.Money.payLeft _ _ _ q127 _ q125)
                     have q130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _
                       (@HeckeWeil.Money.payLeft 40960000 _ q78 q80 q50 (@HeckeWeil.Money.payLeaf 0 40960000 q50))
                     let q131 := HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + (q115 + q69)
                     have q132 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q130)
                     let q133 := HeckeWeil.Money.scale 0 q50
                     let q134 := q133 + q80 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
                     have q135 := HeckeWeil.Money.payScale 20480000 2 (q131 + (q126 + q134)) (q131 + q127) q50 q132
                     have q136 := HeckeWeil.Money.payLeft _ _ _ q134 _ (@HeckeWeil.Money.payRight 20480000 _ q76 q74 q51 (@HeckeWeil.Money.payLeft 20480000 _ q75 _ q51 (HeckeWeil.Money.payLeaf 0 20480000 q51)))
                     have q139 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _
                       (@HeckeWeil.Money.payRight 40960000 _ q80 q133 q79 (@HeckeWeil.Money.payLeaf 0 40960000 q79))
                     have q140 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q139)
                     have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1))) _
                       (@HeckeWeil.Money.payRight 40960000 q69 _ q115 q67 (@HeckeWeil.Money.payRight 40960000 q68 _ _ q67 (@HeckeWeil.Money.payLeaf 40960000 40960000 q67)))
                     let q142 := HeckeWeil.Money.scale 0 q79
                     have q143 := HeckeWeil.Money.payLeft _ _ _ (q77 + (q133 + q142 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q141
                     have q144 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payLeaf 0 40960000 q50)
                     have q145 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q144
                     have q146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000
                       (Real.log 1)) + (q115 + (HeckeWeil.Money.scale 20480000 q53 + HeckeWeil.Money.scale 81920000 q67))) _ (HeckeWeil.Money.payRight _ _ _ q77 _ q145)
                     let q148 := q78 + q142
                     let q149 := q148 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
                     have q150 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q55)
                     have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000
                       (Real.log 1))) _ q150
                     have q152 := HeckeWeil.Money.payLeft _ _ _ (q77 + q149) _ q151
                     have q153 := HeckeWeil.Money.payLeft _ _ _ (q77 + q149) _ q141
                     have q154 := HeckeWeil.Money.payRight _ _ _ q98 _ (@HeckeWeil.Money.payLeft 40960000 q77 _ q149 q73 (@HeckeWeil.Money.payLeft 40960000 q74 _ q76 q73 (@HeckeWeil.Money.payLeaf 40960000 40960000 q73)))
                     have q160 := fun (q155 : 0 < q43) (q156 : 0 ≤ q42) => have q159 := (fun (q157 : q28 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q157 q156) q155 :); (HeckeWeil.Money.refuteLe _ _ q159 :)
                     let q164 := HeckeWeil.Money.scale 81920000 q73 + q76
                     let q165 := q164 + q149
                     have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 326854842676 1)
                     have q167 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q166)
                     let q168 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + q70 + q165
                     have q169 := HeckeWeil.Money.payScale 47158396 6931 q168 (q98 + q165) 1 q167
                     have q170 := HeckeWeil.Money.payLeaf 471563480000 471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q170
                     have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q171
                     have q173 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q172)
                     let q174 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 943147440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + q70 + q165
                     have q175 := HeckeWeil.Money.payScale 47158396 10000 q168 q174 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q173
                     have q177 := HeckeWeil.Money.payLeaf 471631510000 471515930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have q178 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q177
                     have q179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q178
                     have q180 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q179)
                     let q181 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + q70 + q165
                     have q182 := HeckeWeil.Money.payScale 47151593 10000 q181 q174 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q180
                     let q183 := HeckeWeil.Money.scale 326854842676 1 + (HeckeWeil.Money.scale 471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20480000 (Real.log 1)) + q70 + q165
                     have q184 := HeckeWeil.Money.payScale 47151593 6932 q181 q183 1 (@HeckeWeil.Money.payLeft 326854842676 _ _ q165 _ (@HeckeWeil.Money.payLeft 326854842676 _ _ q70 _ (@HeckeWeil.Money.payLeft 326854842676 _ _ _ _
                       (HeckeWeil.Money.payLeaf 0 326854842676 1))))
                     have q185 := HeckeWeil.Money.payLeaf 471583960000 47550000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q185
                     have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1) _ q186
                     have q188 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q187)
                     let q189 := q91 + q165
                     have q190 := HeckeWeil.Money.payScale 5000 9510 q189 q183 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q188
                     have q191 := HeckeWeil.Money.payRight _ _ _ q91 _ (@HeckeWeil.Money.payRight 20480000 q149 _ q164 _ (@HeckeWeil.Money.payRight 20480000 _ _ q148 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ q95)))
                     have q192 := HeckeWeil.Money.payScale 5000 4096 q189 (q91 + (q164 + (q148 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 4 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q191
                     have q193 := HeckeWeil.Money.payLeft _ _ _ (q148 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _
                       (@HeckeWeil.Money.payLeft 40960000 q74 _ q76 q73 (@HeckeWeil.Money.payLeaf 40960000 40960000 q73))
                     have q194 := HeckeWeil.Money.payRight _ _ _ q78 _ (HeckeWeil.Money.payLeaf 0 40960000 q79)
                     have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q194
                     have q196 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q195)
                     have q203 := fun (q49 : HeckeWeil.Money.scale 2 q50 = q51) (q52 : q51 = Real.log (HeckeWeil.Money.NormLemma.qp 0 9) + q53) (q54 : HeckeWeil.Money.scale 2 q55 = q53) (q56 : 0 < q3) (q57 : HeckeWeil.Money.scale 9510
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q58 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q59 : Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
                       (q60 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q61 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0))) (q62 : Real.log 1 = 0) (q63 : q34 < q43) (q64 : 0 ≤ q42) => have q84 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q83 (@HeckeWeil.Money.payZero 20480000 _)
                       (HeckeWeil.Money.weakenEq _ _ q62) :); have q94 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q93 (@HeckeWeil.Money.weakenEq _ _ q59) :); have q107 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q100 q104) (HeckeWeil.Money.payRight _ _ _ q98 _ q106) (@HeckeWeil.Money.flipEq _ _ q58) :); have q108 := (HeckeWeil.Money.stepLL _ _ _ q84
                       (HeckeWeil.Money.stepLL _ _ _ q94 q107) :); have q118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q109) q117 (@HeckeWeil.Money.flipEq _ q53 q54) :);
                       have q129 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q116 _ q120) q128 (@HeckeWeil.Money.weakenEq q51 _ q52) :); have q137 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q135
                       (HeckeWeil.Money.payRight _ _ _ q131 _ q136) (@HeckeWeil.Money.weakenEq _ q51 q49) :); have q138 := (HeckeWeil.Money.stepLL _ _ _ q118 (HeckeWeil.Money.stepLL _ _ _ q129 q137) :); have q202 := (fun (q65 : 0 < q43) =>
                       have q147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q140 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q143 q146) (@HeckeWeil.Money.weakenEq q79 _ (@HeckeWeil.Money.DB.mulLogP q28 q42 q65)) :);
                       have q161 := (HeckeWeil.Money.DB.mulPP _ _ q56 (HeckeWeil.Money.protectCut _ q160 q65 q64) :); have q162 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q161) :);
                       have q163 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q152 q153) q154 q162 :); have q176 := (HeckeWeil.Money.stepLT _ _ _ q163 (HeckeWeil.Money.payLt _ _ _ _ _ _ q169 q175 q61) :);
                       have q197 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q91 _ q193) q196 (HeckeWeil.Money.DB.logPosLt _ _ q161 q63) :); have q198 := (HeckeWeil.Money.stepLT _ _ _
                       (HeckeWeil.Money.payLe _ _ _ _ _ _ q190 q192 q57) q197 :); have q199 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q182 q184 q60) q198 :); have q200 := (HeckeWeil.Money.stepTT _ _ _
                       (HeckeWeil.Money.stepLT _ _ _ q147 q176) q199 :); have q201 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q108 q138) q200 :); (HeckeWeil.Money.crash _ q201 :) :); (HeckeWeil.Money.refuteLt _ _ q202 :)
                     have q204 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 9 q2) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
                     have q205 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 9 q2) (scale_pos c.q)
                     have q206 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.relax _ _ (scale_pos c.q))
                     have q207 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
                     have q208 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                     have q209 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
                     have q210 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                     have q211 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                     have q212 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                     have q213 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q211 q212
                     have q214 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q210 q213)
                     have q215 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q214) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                     have q216 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q215
                     have q217 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                     have q218 := HeckeWeil.Money.NormLemma.tr _ _ _ q209 (HeckeWeil.Money.NormLemma.tr _ _ _ q216 q217)
                     have q219 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q218
                     have q220 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q219
                     have q221 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
                     have q222 := HeckeWeil.Money.NormLemma.co Real.sqrt _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q220 q221)
                     have q223 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                       (@HeckeWeil.Money.NormLemma.ticomm q4 _))
                     have q224 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q223
                     have q225 := HeckeWeil.Money.NormLemma.tr _ _ _ q224 (HeckeWeil.Money.NormLemma.ti1' q28)
                     have q226 := HeckeWeil.Money.NormLemma.tr _ (1 * (q4 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q225
                     have q227 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q222 q226
                     have q228 := HeckeWeil.Money.NormLemma.tr _ _ _ q227 (HeckeWeil.Money.NormLemma.ticomm q42 q28)
                     have q229 := HeckeWeil.Money.NormLemma.tr _ (q3 * (q4 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv q3 (L u)) (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ q28 (@HeckeWeil.Money.NormLemma.rr q3) q223)
                     have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q4) _ (HeckeWeil.Money.payLeaf 1 1 q5)
                     have q235 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7)) :) _ q234
                     have q236 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q4 + q6 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7) + HeckeWeil.Money.scale 100 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7))) :)
                     have q246 := fun (q238 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q239 : HeckeWeil.Money.scale 10000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q241 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q238 :);
                       have q242 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                       (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q239 :); have q245 := (fun (q240 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                       have q243 := (HeckeWeil.Money.stepTL _ _ _ q242 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                       (@HeckeWeil.Money.payZero 10000 _) q240) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q241 q243) :) :); (HeckeWeil.Money.refuteLe _ _ q245 :)
                     have q247 := HeckeWeil.Money.protectCut _ q246 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                     have q248 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                     have q249 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q248
                     have q250 := HeckeWeil.Money.NormLemma.tr _ _ _ q249 (@HeckeWeil.Money.NormLemma.ti1' _)
                     have q251 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q250
                     have q252 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q251) (HeckeWeil.Money.NormLemma.rr q7)
                     have q253 := HeckeWeil.Money.Translate.yes _ _ q252 (Param.t_big u.base)
                     have q254 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q253
                     have q255 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q4 + q6 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7) + HeckeWeil.Money.scale 100 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7))) :)
                     have q256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q4 + q6) _ q15
                     have q257 := HeckeWeil.Money.payLt _ _ _ _ _ _ q255 q256 (HeckeWeil.Money.DB.mulPP _ _ q247 q254)
                     have q260 := fun (q1 : ¬√(q2 * 0.1) * (1 / L u) ≤ q3 / L u) => have q230 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q228 q229) q1 :); have q231 := (HeckeWeil.Money.protectCut _ q203
                       (HeckeWeil.Money.DB.sqrtLog _ q204) (HeckeWeil.Money.DB.mulLogP _ _ q205) q206 (HeckeWeil.Money.DB.sqrtP _ (scale_pos c.q)) q207 (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl)
                       (HeckeWeil.Money.LogConst.ratLog 0 9) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (HeckeWeil.Money.refuteLe _ _ q230) (Real.sqrt_nonneg q41) :);
                       have q232 := (HeckeWeil.Money.protectCut _ q48 q231 (HeckeWeil.Money.refuteLe _ _ q230) :); have q233 := (HeckeWeil.Money.protectCut _ q39 q232 (Real.sqrt_nonneg q2) :);
                       have q237 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q235 q236 (HeckeWeil.Money.protectCut _ q32 q233) :); have q258 := (HeckeWeil.Money.stepLT _ _ _ q26 (HeckeWeil.Money.stepTT _ _ _ q237 q257) :);
                       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q20 q258) :)
                     exact Classical.byContradiction q260))

variable [PriceTheory] {c} {w : WorkshopV d (scale c.q)} {N : ℕ} [NeZero N]
variable {J : ArchKitV d.arena} {Y Z : c.Flag}

lemma Primer.close_work (h : c.Primer w J N Y Z) :
    dist (clip Y (-C0) C0) (c.work N Z) ≤ √(scale c.q) / u.L^(0.04:ℝ) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q1 := @Flag._proof_1 qi1 qi2 u d c
   have q2 := @Cut._proof_1 qi1 qi2 u d c
   have q3 := @Flag._proof_2 qi1 qi2 u d c
   have q4 := @dist_triangle (Flag c) ((instFlagsF (Cut c)).toWBTCone.toPseudoMetricSpace) (clip Y (-C0) C0) Z (work c N Z)
   have q5 := @dist_comm (Flag c) ((instFlagsF (Cut c)).toWBTCone.toPseudoMetricSpace) (clip Y (-C0) C0) Z
   let q6 := dist Z (work c N Z)
   let q7 := scale c.q
   let q8 := √q7
   have q9 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (_a + q6) (@HDiv.hDiv ℝ ℝ ℝ _ q8 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04))) q5
   let q11 := dist Z (clip Y (-C0) C0)
   let q12 := q11 + q6
   let q13 := Real.log (Nat.cast (Param.r u.base))
   have q14 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q20 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q24 := fun (q15 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q16 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q18 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q15 :); have q19 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q16 :); have q23 := (fun (q17 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q21 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q20 q17 :); have q22 := (HeckeWeil.Money.stepTT _ _ _ q18 (HeckeWeil.Money.stepTT _ _ _ q19 q21) :);
     (HeckeWeil.Money.crash _ q22 :) :); (HeckeWeil.Money.refuteLt _ _ q23 :)
   have q25 := HeckeWeil.Money.protectCut _ q24 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q26 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q14 2) HeckeWeil.Money.DB.onePos q25
   have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q28 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q29 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q28
   have q30 := HeckeWeil.Money.NormLemma.tr _ _ _ q29 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q30
   let q32 : ℝ := Nat.cast u.base.t
   have q33 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q31) (HeckeWeil.Money.NormLemma.rr q32)
   have q34 := HeckeWeil.Money.Translate.yes _ _ q33 (Param.t_big u.base)
   have q35 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q34
   let q37 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q32)
   let q38 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q32
   have q41 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q37) _ (HeckeWeil.Money.payLeaf 0 1 q38)
   have q42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q13) _ q41
   have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q38) _ (HeckeWeil.Money.payLeaf 1 1 q37)
   have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q13) _ q43
   have q49 := fun (q36 : q37 = q38) (q39 : q37 ≤ q13) => have q45 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q42 q44 (HeckeWeil.Money.flipEq _ _ q36) :); have q48 := (fun (q40 : q13 < q38) => have q46 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q37 q13 q44 (@HeckeWeil.Money.payLeft 1 _ _ _ q13 (@HeckeWeil.Money.payLeaf 1 1 q13)) q39) (@HeckeWeil.Money.payLt 0 _ _ _ q13 q38 (@HeckeWeil.Money.payLeft 1 _ _ _ q13
     (@HeckeWeil.Money.payLeaf 1 1 q13)) q42 q40) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q45 q46) :) :); (HeckeWeil.Money.refuteLt _ _ q48 :)
   have q50 := HeckeWeil.Money.NormLemma.ticomm q32 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q51 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q52 := HeckeWeil.Money.DB.rpPos _ q32 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q53 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
   have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q32 q32
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q32)))
   have q55 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q53 q54) (Param.r_eq u.base)
   have q56 := HeckeWeil.Money.DB.logPosLe _ _ q52 (HeckeWeil.Money.flipEq _ _ q55)
   have q57 := HeckeWeil.Money.protectCut _ q49 (HeckeWeil.Money.DB.rpLog _ _ _ q50 q51) q56
   have q58 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q13) (HeckeWeil.Money.DB.mulPP _ _ q26 q35) q57
   let q60 := HeckeWeil.Money.NormLemma.qp 99 0 * q13
   have q64 := fun (q59 : q60 ≤ 0) => have q63 := (fun (q61 : 0 < q13) => have q62 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q13) q61 :); (HeckeWeil.Money.absurdLt _ _ q62 q59 :) :);
     (HeckeWeil.Money.refuteLt _ _ q63 :)
   let q66 := q60⁻¹
   have q70 := fun (q65 : q66 ≤ 0) => have q69 := (fun (q67 : 0 < q60) => have q68 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q60) q67 :); (HeckeWeil.Money.absurdLt _ _ q68 q65 :) :); (HeckeWeil.Money.refuteLt _ _ q69 :)
   let q72 := q66 * q8
   have q77 := fun (q71 : q72 ≤ 0) (q73 : 0 < q8) => have q76 := (fun (q74 : 0 < q66) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q74 q73) q71 :); (HeckeWeil.Money.refuteLt _ _ q76 :)
   let q79 := HeckeWeil.Money.scale 1 q60
   let q80 := HeckeWeil.Money.scale 100 q13
   let q82 := Real.log q38
   let q83 := Real.log q13
   let q84 := Real.log q32
   let q85 := q60 ^ HeckeWeil.Money.NormLemma.qp 0 24
   let q86 := q85⁻¹
   let q87 := q86 * q8
   let q88 := Real.log q87
   let q89 := Real.log q86
   let q90 := Real.log q8
   let q91 := Real.log q60
   let q92 := Real.log q72
   let q93 := Real.log q66
   let q94 := Real.log q85
   let q95 := HeckeWeil.Money.scale 25 q94
   let q96 := HeckeWeil.Money.scale 1 q91
   let q97 := -q91
   let q98 := -q94
   let q99 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q92
   let q101 := HeckeWeil.Money.scale 2 q72
   let q103 := HeckeWeil.Money.scale 2 q11
   let q107 := q60 ^ HeckeWeil.Money.NormLemma.qp 0 9
   let q108 := Real.log q107
   let q112 := Real.log q7
   let q125 := q107⁻¹
   let q126 := q125 * q7
   let q132 := Real.log q125
   let q134 := Real.log (q11 ^ 2)
   let q135 := Real.log q11
   let q141 := HeckeWeil.Money.scale 4096000000 q89
   let q142 := HeckeWeil.Money.scale 4096000000 q90
   let q143 := q142 + HeckeWeil.Money.scale 2048000000 q112
   let q144 := q141 + q143
   let q145 := HeckeWeil.Money.scale 204800000 q91
   have q146 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q94
   have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q146
   have q148 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q145 _ q147)
   let q149 := HeckeWeil.Money.scale 40960000 q83
   let q150 := HeckeWeil.Money.scale 81920000 (Real.log 1) + q149
   let q151 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q150
   let q152 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q151
   let q153 := HeckeWeil.Money.scale 4096000000 q88
   let q154 := HeckeWeil.Money.scale 2048000000 q134
   let q155 := HeckeWeil.Money.scale 2048000000 q108
   let q156 := HeckeWeil.Money.scale 2048000000 q132
   let q157 := Real.log q126
   let q158 := HeckeWeil.Money.scale 2048000000 q157
   let q159 := q155 + (q156 + q158)
   let q160 := q153 + (q154 + HeckeWeil.Money.scale 4096000000 q135) + q159
   let q161 := HeckeWeil.Money.scale 40960000 q82 + HeckeWeil.Money.scale 40960000 q84
   let q162 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q161
   let q163 := q162 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q164 := q160 + q163
   have q165 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q152 _ q148)
   let q166 := HeckeWeil.Money.scale 8192000000 q94
   have q167 := HeckeWeil.Money.payRight _ _ _ (q145 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q166)) _ (@HeckeWeil.Money.payLeft 4096000000 q141 _ q143 q89
     (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q89))
   have q168 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q152 _ q167)
   have q170 := HeckeWeil.Money.payLeft _ _ _ q159 _ (@HeckeWeil.Money.payRight 4096000000 _ _ q153 q135 (@HeckeWeil.Money.payRight 4096000000 _ _ q154 q135 (@HeckeWeil.Money.payLeaf 0 4096000000 q135)))
   let q171 := HeckeWeil.Money.scale 8192000000 q89
   let q172 := q171 + q143
   let q173 := q145 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q166) + q172
   let q174 := q152 + q173
   have q175 := HeckeWeil.Money.payRight _ _ _ q174 _ (HeckeWeil.Money.payLeft _ _ _ q163 _ q170)
   let q176 := HeckeWeil.Money.scale 0 q135
   let q177 := q154 + q176
   let q178 := q153 + q177 + q159
   have q179 := HeckeWeil.Money.payScale 2048000000 2 (q174 + (q178 + q163)) (q174 + q164) q135 q175
   have q180 := HeckeWeil.Money.payLeft _ _ _ q159 _ (@HeckeWeil.Money.payRight 2048000000 q177 _ q153 q134 (@HeckeWeil.Money.payLeft 2048000000 q154 _ q176 q134 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 q134)))
   have q181 := HeckeWeil.Money.payRight _ _ _ q174 _ (HeckeWeil.Money.payLeft _ _ _ q163 _ q180)
   let q183 := HeckeWeil.Money.scale 4096000000 q134 + q176
   let q184 := q153 + q183
   have q185 := HeckeWeil.Money.payRight _ _ _ q184 _ (@HeckeWeil.Money.payRight 2048000000 _ _ q155 q132 (@HeckeWeil.Money.payLeft 2048000000 _ q156 q158 q132 (@HeckeWeil.Money.payLeaf 0 2048000000 q132)))
   have q186 := HeckeWeil.Money.payRight _ _ _ q174 _ (HeckeWeil.Money.payLeft _ _ _ q163 _ q185)
   let q187 := HeckeWeil.Money.scale 0 q132 + q158
   have q188 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payLeaf 0 2048000000 q108)
   have q189 := HeckeWeil.Money.payLeft _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q188)
   have q190 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q174 _ q189)
   have q192 := HeckeWeil.Money.payLeaf 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q192
   have q194 := HeckeWeil.Money.payLeft _ _ _ q173 _ (HeckeWeil.Money.payLeft _ _ _ q151 _ q193)
   let q195 := q184 + (HeckeWeil.Money.scale 0 q108 + q187)
   let q196 := q195 + q163
   let q197 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q151 + q173
   let q198 := q197 + q196
   have q199 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q198 (q174 + q196) 1 (HeckeWeil.Money.payLeft _ _ _ q196 _ q194)
   have q200 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1) _ q200
   have q202 := HeckeWeil.Money.payLeft _ _ _ q173 _ (HeckeWeil.Money.payLeft _ _ _ q151 _ q201)
   have q203 := HeckeWeil.Money.payScale 40960000 1 q198 (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q151 + q173 + q196)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q196 _ q202)
   have q205 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q205
   have q207 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q206)
   have q211 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log 1)
   have q212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q149 _ q211)
   have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q212
   have q214 := HeckeWeil.Money.payLeft _ _ _ (q195 + (q162 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q213)
   have q216 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q216
   have q218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q217
   have q219 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q218)
   let q220 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 163840000 (Real.log 1) + q149))
   let q221 := q220 + q173
   let q222 := q195 + (q162 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q223 := HeckeWeil.Money.payScale 40960000 1 (q221 + q222) (q221 + (q195 + (q162 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q221 _ q219)
   have q224 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q224
   have q226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q225
   have q227 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q226)
   have q228 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q223 (HeckeWeil.Money.payRight _ _ _ q221 _ q227)
   have q229 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q230 := HeckeWeil.Money.payRight _ _ _ q145 _ (HeckeWeil.Money.payLeft _ _ _ q166 _ q229)
   have q231 := HeckeWeil.Money.payRight _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q172 _ q230)
   let q233 := q145 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q166)
   let q234 := q233 + q172
   have q235 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q236 := HeckeWeil.Money.scale 122880000 (Real.log 1) + q149
   have q237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q235)
   have q238 := HeckeWeil.Money.payLeft _ _ _ q222 _ (HeckeWeil.Money.payLeft _ _ _ q234 _ q237)
   let q239 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236
   let q240 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q239
   let q241 := q240 + q234
   have q242 := HeckeWeil.Money.payScale 40960000 2 (q241 + q222) (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236) + q234 + q222) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q238
   have q243 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
   have q244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q149 _ q243)
   have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q244
   have q246 := HeckeWeil.Money.payLeft _ _ _ q222 _ (HeckeWeil.Money.payLeft _ _ _ q234 _ q245)
   have q247 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q224
   have q248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q247
   have q249 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q248)
   have q252 := HeckeWeil.Money.payRight _ _ _ q233 _ (@HeckeWeil.Money.payRight 2048000000 _ q143 q171 q112 (@HeckeWeil.Money.payRight 2048000000 _ _ q142 q112 (@HeckeWeil.Money.payLeaf 0 2048000000 q112)))
   let q253 := q162 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q254 := q195 + q253
   have q255 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q252)
   have q256 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q90
   have q257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q112) _ q256
   have q258 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payRight _ _ _ q171 _ q257)
   have q259 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q258)
   let q260 := q142 + HeckeWeil.Money.scale 0 q112
   let q261 := q171 + (HeckeWeil.Money.scale 8192000000 q90 + HeckeWeil.Money.scale 0 q112)
   let q262 := q240 + (q233 + q261) + q254
   have q263 := HeckeWeil.Money.payScale 2048000000 2 (q240 + (q233 + (q171 + q260)) + q254) q262 q90 q259
   have q265 := HeckeWeil.Money.payRight _ _ _ q240 _ (@HeckeWeil.Money.payLeft 4096000000 _ q233 q261 q94 (@HeckeWeil.Money.payRight 4096000000 _ _ q145 q94 (@HeckeWeil.Money.payRight 4096000000 _ q166 _ q94 q146)))
   let q266 := HeckeWeil.Money.scale 4096000000 q94
   let q267 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q266
   let q268 := q240 + (q145 + q267 + q261) + q254
   have q269 := HeckeWeil.Money.payScale 163840000 25 q268 q262 q94 (HeckeWeil.Money.payLeft _ _ _ q254 _ q265)
   have q270 := HeckeWeil.Money.payRight _ _ _ q240 _ (@HeckeWeil.Money.payLeft 163840000 _ _ q261 q91 (@HeckeWeil.Money.payLeft 163840000 q145 _ q267 q91 (@HeckeWeil.Money.payLeaf 204800000 163840000 q91)))
   let q271 := q240 + (HeckeWeil.Money.scale 368640000 q91 + q267 + q261) + q254
   have q272 := HeckeWeil.Money.payScale 163840000 1 q268 q271 q91 (HeckeWeil.Money.payLeft _ _ _ q254 _ q270)
   have q274 := HeckeWeil.Money.payRight _ _ _ q240 _ (@HeckeWeil.Money.payLeft 204800000 _ _ q261 q91 (@HeckeWeil.Money.payLeft 204800000 _ _ q267 q91 (@HeckeWeil.Money.payLeaf 163840000 204800000 q91)))
   let q275 := HeckeWeil.Money.scale 163840000 q91 + q267 + q261
   let q276 := q240 + q275
   let q277 := q276 + q254
   have q278 := HeckeWeil.Money.payScale 204800000 1 q277 q271 q91 (HeckeWeil.Money.payLeft _ _ _ q254 _ q274)
   let q282 := HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 0 q83
   let q283 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q282
   let q284 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q283
   have q285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 q91) _ (HeckeWeil.Money.payLeft _ _ _ q266 _ q229)
   have q286 := HeckeWeil.Money.payRight _ _ _ q284 _ (HeckeWeil.Money.payLeft _ _ _ q261 _ q285)
   let q287 := q184 + (q155 + q187) + q253
   have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 40960000 q83)
   have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q288
   have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q289
   have q291 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q290)
   have q292 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q287 _ q286) q291
   have q293 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q266) _ (HeckeWeil.Money.payLeaf 163840000 40960000 q91)
   have q294 := HeckeWeil.Money.payRight _ _ _ q284 _ (HeckeWeil.Money.payLeft _ _ _ q261 _ q293)
   have q299 := fun (q295 : 0 < q66) => have q298 := (fun (q296 : q60 ≤ 0) => have q297 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q60) q296 :); (HeckeWeil.Money.absurdLe _ _ q297 q295 :) :);
     (HeckeWeil.Money.refuteLe _ _ q298 :)
   have q305 := fun (q300 : 0 < q72) (q301 : 0 ≤ q8) => have q304 := (fun (q302 : q66 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q302 q301) q300 :); (HeckeWeil.Money.refuteLe _ _ q304 :)
   have q309 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q89
   let q310 := q145 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q266)
   have q311 := HeckeWeil.Money.payRight _ _ _ q310 _ (HeckeWeil.Money.payLeft _ _ _ q260 _ q309)
   have q312 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q284 _ q311)
   have q313 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q312 (@HeckeWeil.Money.payLeft 4096000000 _ _ q287 q90 (@HeckeWeil.Money.payRight 4096000000 _ _ q284 q90 (@HeckeWeil.Money.payRight 4096000000 _ q261 q310 q90
     (HeckeWeil.Money.payRight _ _ _ q171 _ q257))))
   have q314 := HeckeWeil.Money.payLeft _ _ _ (q155 + q187) _ (@HeckeWeil.Money.payLeft 4096000000 q153 _ q183 q88 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q88))
   let q315 := q284 + (q310 + (q141 + q260))
   have q316 := HeckeWeil.Money.payRight _ _ _ q315 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q314)
   let q321 := HeckeWeil.Money.scale 8192000000 q88
   let q322 := q321 + q183
   have q323 := HeckeWeil.Money.payRight _ _ _ q322 _ (@HeckeWeil.Money.payRight 2048000000 _ q187 q155 q157 (@HeckeWeil.Money.payRight 2048000000 _ q158 _ q157 (@HeckeWeil.Money.payLeaf 0 2048000000 q157)))
   have q324 := HeckeWeil.Money.payRight _ _ _ q315 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q323)
   have q325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q157) _ (HeckeWeil.Money.payLeaf 0 2048000000 q132)
   have q326 := HeckeWeil.Money.payRight _ _ _ q322 _ (HeckeWeil.Money.payRight _ _ _ q155 _ q325)
   have q327 := HeckeWeil.Money.payRight _ _ _ q315 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q326)
   have q328 := HeckeWeil.Money.payRight _ _ _ q141 _ (@HeckeWeil.Money.payRight 2048000000 _ _ q142 q112 (@HeckeWeil.Money.payLeaf 0 2048000000 q112))
   have q329 := HeckeWeil.Money.payRight _ _ _ q284 _ (HeckeWeil.Money.payRight _ _ _ q310 _ q328)
   let q330 := q155 + (q156 + HeckeWeil.Money.scale 0 q157)
   let q331 := q322 + q330
   have q332 := HeckeWeil.Money.payLeft _ _ _ (q331 + q253) _ q329
   have q338 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q339 := HeckeWeil.Money.scale 0 q84
   have q340 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q82 + q339) _ q338
   have q341 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q340
   let q342 := q310 + q144
   let q343 := q284 + q342
   have q344 := HeckeWeil.Money.payRight _ _ _ q343 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q341)
   have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q82) _ (HeckeWeil.Money.payLeaf 0 40960000 q84)
   have q346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q345
   have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q346
   have q348 := HeckeWeil.Money.payRight _ _ _ q343 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q347)
   have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 40960000 _ _ q339 q82 (@HeckeWeil.Money.payLeaf 40960000 40960000 q82))
   have q350 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q349
   have q351 := HeckeWeil.Money.payRight _ _ _ q343 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q350)
   have q354 := HeckeWeil.Money.payLeaf 0 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1
   have q355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q354
   have q356 := HeckeWeil.Money.payLeft _ _ _ q342 _ (HeckeWeil.Money.payLeft _ _ _ q283 _ q355)
   let q357 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 q82 + q339)
   let q358 := q331 + (q357 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q359 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q283 + q342 + q358
   have q360 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997292506372 6931 q359 (q343 + q358) 1 (HeckeWeil.Money.payLeft _ _ _ q358 _ q356)
   have q361 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q282 _ q361)
   have q363 := HeckeWeil.Money.payLeft _ _ _ q358 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q362)
   let q364 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999945854223440000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q282) + q342 + q358
   have q365 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997292506372 10000 q359 q364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q363
   have q366 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925253930000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972928969510000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q282 _ q366)
   have q368 := HeckeWeil.Money.payLeft _ _ _ q358 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q367)
   let q369 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925253930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q282
   let q370 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q369 + q342 + q358
   have q371 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997292896951 10000 q370 q364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q368
   have q372 := HeckeWeil.Money.payLeaf 0 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1
   have q373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q372
   have q374 := HeckeWeil.Money.payLeft _ _ _ q342 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q373)
   let q375 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q369 + q342 + q358
   have q376 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997292896951 6932 q370 q375 1 (HeckeWeil.Money.payLeft _ _ _ q358 _ q374)
   have q379 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q282 _ q379)
   have q381 := HeckeWeil.Money.payLeft _ _ _ q358 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q380)
   let q382 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q282) + q342
   let q383 := q382 + q358
   have q384 := HeckeWeil.Money.payScale 10000 19021 q383 q375 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q381
   have q385 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q216
   have q386 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q385
   have q387 := HeckeWeil.Money.payRight _ _ _ q331 _ (HeckeWeil.Money.payRight _ _ _ q357 _ q386)
   have q388 := HeckeWeil.Money.payScale 10000 4096 q383 (q382 + (q331 + (q357 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q382 _ q387)
   have q389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 q82) _ (HeckeWeil.Money.payLeaf 0 40960000 q84)
   have q390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q389
   have q391 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q390
   have q392 := HeckeWeil.Money.payRight _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q391)
   have q394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q84) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q82)
   have q395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q394
   have q396 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q395
   have q397 := HeckeWeil.Money.payRight _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q396)
   let q398 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q161 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q288
   have q400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q399
   have q401 := HeckeWeil.Money.payLeft _ _ _ (q331 + q398) _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q400)
   have q404 := HeckeWeil.Money.payRight _ _ _ q321 _ (@HeckeWeil.Money.payLeft 2048000000 q154 _ q176 q134 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 q134))
   have q405 := HeckeWeil.Money.payLeft _ _ _ q398 _ (HeckeWeil.Money.payLeft _ _ _ q330 _ q404)
   let q406 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236) + q342
   have q407 := HeckeWeil.Money.payRight _ _ _ (q321 + q177) _ (@HeckeWeil.Money.payRight 2048000000 _ _ q155 q157 (@HeckeWeil.Money.payRight 2048000000 _ q158 q156 q157 (@HeckeWeil.Money.payLeaf 0 2048000000 q157)))
   have q408 := HeckeWeil.Money.payRight _ _ _ q406 _ (HeckeWeil.Money.payLeft _ _ _ q398 _ q407)
   have q414 := fun (q409 : q99 < q88) (q410 : 0 < q87) => have q413 := (fun (q411 : q87 ≤ q101) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q87 q88 (@HeckeWeil.Money.Bridge.right q87) _ q101 q99
     (@HeckeWeil.Money.Bridge.dyadic _ q72 q92 (@HeckeWeil.Money.Bridge.right q72) 1) q410 q411) q409 :); (HeckeWeil.Money.refuteLe _ _ q413 :)
   have q419 := HeckeWeil.Money.payLeft _ _ _ q398 _ (@HeckeWeil.Money.payLeft 4096000000 _ _ q159 q88 (@HeckeWeil.Money.payLeft 4096000000 q153 q321 q177 q88 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q88)))
   have q420 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000 4096000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q420)
   let q422 := q178 + q398
   have q423 := HeckeWeil.Money.payLeft _ _ _ q422 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q421)
   have q424 := HeckeWeil.Money.payScale 4096000000 1 (q406 + q422) (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q239 + q342 + q422) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q423
   have q425 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q424 (@HeckeWeil.Money.payRight 4096000000 q422 _ _ q135 (@HeckeWeil.Money.payLeft 4096000000 q178 q160 q398 q135 q170))
   have q428 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
   have q429 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q149 _ q428)
   have q430 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q429
   let q431 := q160 + q398
   have q432 := HeckeWeil.Money.payLeft _ _ _ q431 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q430)
   have q433 := HeckeWeil.Money.payLeft _ _ _ q431 _ (@HeckeWeil.Money.payLeft 81920000 _ q152 q342 _ (@HeckeWeil.Money.payRight 81920000 _ q151 _ _ (@HeckeWeil.Money.payLeft 81920000 _ _ q150 _ q235)))
   let q434 := q152 + q342
   have q435 := HeckeWeil.Money.payScale 40960000 2 (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q150) + q342 + q431) (q434 + q431) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q433
   have q436 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q338)
   have q437 := HeckeWeil.Money.payRight _ _ _ q434 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q436)
   have q443 := fun (q78 : q79 = q80 → q37 = q38 → 0 < q60 → q13 ≤ q37 → 0 < q38) (q81 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q82 ≤ q83 → q82 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q84 → q88 = q89 + q90 → q91 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q83 → q92 = q93 + q90 → q95 = q96 → Real.log
     (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q84 → HeckeWeil.Money.scale 19021 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0) → HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q93 = q97 → q89 = q98 → q99 < q88)
     (q100 : q12 = q12 → q87 < q12 → q6 ≤ q72 → 0 < q72 → q101 < q87 → 0 < q11) (q102 : q12 = q12 → q87 < q12 → q6 ≤ q72 → q101 < q87 → q87 ≤ q103) (q104 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q105 : q38 ≤ q13) (q106 : HeckeWeil.Money.scale 10 q108 = q96) (q109 : q95 = q96) (q110 : q13 ≤ q37)
     (q111 : HeckeWeil.Money.scale 2 q90 = q112) (q113 : q37 = q38) (q114 : 0 < q8) (q115 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q84) (q116 : HeckeWeil.Money.scale 19021 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q117 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q118 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q119 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q120 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q121 : Real.log 1 = 0) (q122 : 0 < q7) (q123 : q6 ≤ q72) (q124 : (q11 ^ 2 ≤ q126 :)) (q127 : q87 < q12) (q128 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q129 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q130 : q93 = q97) (q131 : q132 = -q108) (q133 : q134 = HeckeWeil.Money.scale 2 q135) (q136 : q12 = q12) (q137 : 0 ≤ q8) (q138 : q89 = q98) (q139 : q79 = q80) => have q169 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payNeg _ _ _ _ q165) q168 (HeckeWeil.Money.flipEq _ _ q138) :); have q182 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q179 q181 (@HeckeWeil.Money.flipEq q134 _ q133) :);
     have q191 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q186 q190 (@HeckeWeil.Money.weakenEq q132 _ q131) :); have q204 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q199 q203 (@HeckeWeil.Money.flipEq _ _ q129) :);
     have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q202) (HeckeWeil.Money.payRight _ _ _ q197 _ q207) (@HeckeWeil.Money.flipEq _ _ q128) :); have q209 := (HeckeWeil.Money.stepLL _ _ _ q191
     (HeckeWeil.Money.stepLL _ _ _ q204 q208) :); have q210 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q169 q182) q209 :); have q215 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) q214
     (HeckeWeil.Money.flipEq _ _ q121) :); have q232 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q228 (HeckeWeil.Money.payLeft _ _ _ q222 _ q231) (@HeckeWeil.Money.flipEq _ _ q118) :); have q250 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q242 q246) (HeckeWeil.Money.payRight _ _ _ q241 _ q249) (@HeckeWeil.Money.flipEq _ _ q117) :); have q251 := (HeckeWeil.Money.stepLL _ _ _ q215 (HeckeWeil.Money.stepLL _ _ _ q232 q250) :);
     have q264 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q255 q263 (@HeckeWeil.Money.flipEq _ q112 q111) :); have q273 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q272 (HeckeWeil.Money.weakenEq _ _ q109) :);
     have q279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q278 (@HeckeWeil.Money.payScale 204800000 10 q277 _ q108 (@HeckeWeil.Money.payRight 2048000000 q254 _ q276 q108 (@HeckeWeil.Money.payLeft 2048000000 q195 _ q253 q108
     (HeckeWeil.Money.payRight _ _ _ q184 _ q188)))) (@HeckeWeil.Money.flipEq _ q96 q106) :); have q280 := (HeckeWeil.Money.stepLL _ _ _ q264 (HeckeWeil.Money.stepLL _ _ _ q273 q279) :); have q281 := (HeckeWeil.Money.stepLL _ _ _ q210
     (HeckeWeil.Money.stepLL _ _ _ q251 q280) :); have q377 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q360 q365 q120) (HeckeWeil.Money.payLt _ _ _ _ _ _ q371 q376 q119) :);
     have q393 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ q382 _ (@HeckeWeil.Money.payRight 40960000 _ _ q331 _ (@HeckeWeil.Money.payRight 40960000 _ _ q357 _ q206))) q392 q115 :);
     have q438 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q432 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q435 q437) q104 :); have q442 := (fun (q140 : 0 < q72) => have q306 := (HeckeWeil.Money.protectCut _ q299
     (HeckeWeil.Money.protectCut _ q305 q140 q137) :); have q307 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q306) :); have q308 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q292
     (HeckeWeil.Money.payLeft _ _ _ q287 _ q294) q307 :); have q317 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 24) q306 :); have q318 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q85) q317 :);
     have q319 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q318 q114) :); have q320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q316 (HeckeWeil.Money.flipEq _ _ q319) :); have q333 := (HeckeWeil.Money.DB.rpPos _
     (HeckeWeil.Money.NormLemma.qp 0 9) q306 :); have q334 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q107) q333 :); have q335 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q334 q122) :);
     have q336 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q324 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q327 q332) (HeckeWeil.Money.weakenEq _ _ q335) :); have q337 := (HeckeWeil.Money.stepLL _ _ _ q308 (HeckeWeil.Money.stepLL _ _ _ q320 q336) :);
     have q352 := (HeckeWeil.Money.DB.mulLogP _ _ (q78 q139 q113 q306 q110) :); have q353 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q344 q348) q351 (HeckeWeil.Money.flipEq _ _ q352) :);
     have q378 := (HeckeWeil.Money.stepLT _ _ _ q337 (HeckeWeil.Money.stepLT _ _ _ q353 q377) :); have q402 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q397 q401 (@HeckeWeil.Money.Bridge.cmpLe _ q38 q82
     (@HeckeWeil.Money.Bridge.right q38) _ q13 q83 (HeckeWeil.Money.Bridge.right q13) (q78 q139 q113 q306 q110) q105) :); have q403 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q384 q388 q116)
     (HeckeWeil.Money.stepLL _ _ _ q393 q402) :); have q415 := (q81 q104 (@HeckeWeil.Money.Bridge.cmpLe _ q38 q82 (@HeckeWeil.Money.Bridge.right q38) _ q13 q83 (HeckeWeil.Money.Bridge.right q13) (q78 q139 q113 q306 q110) q105) q352 q319
     (HeckeWeil.Money.DB.mulLogP _ _ q306) (HeckeWeil.Money.DB.mulLogP _ _ q140) q109 q115 q116 q117 q118 q119 q120 q121 q128 q129 q130 q138 :); have q416 := (HeckeWeil.Money.protectCut _ q414 q415
     (HeckeWeil.Money.DB.mulPP _ _ q318 q114) :); have q417 := (HeckeWeil.Money.DB.evenPos _ 2 (q100 q136 q127 q123 q140 q416) :); have q418 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q406 _ q405) q408
     (HeckeWeil.Money.DB.logPosLe _ _ q417 q124) :); have q426 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q87) _ q103 _ (@HeckeWeil.Money.Bridge.dyadic _ q11 q135 (@HeckeWeil.Money.Bridge.right q11) 1)
     (HeckeWeil.Money.DB.mulPP _ _ q318 q114) (q102 q136 q127 q123 q416) :); have q427 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q406 _ q419) q425 q426 :); have q439 := (HeckeWeil.Money.stepLL _ _ _ q418
     (HeckeWeil.Money.stepLL _ _ _ q427 q438) :); have q440 := (HeckeWeil.Money.stepTL _ _ _ q378 (HeckeWeil.Money.stepLL _ _ _ q403 q439) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q281 q440) :) :);
     (HeckeWeil.Money.refuteLt _ _ q442 :)
   let q449 := HeckeWeil.Money.scale 0 q60
   let q450 := HeckeWeil.Money.scale 100 q38 + HeckeWeil.Money.scale 100 q37
   let q451 := q80 + q449 + q450
   have q452 := HeckeWeil.Money.payScale 1 1 q451 (q80 + q79 + q450) q60 (@HeckeWeil.Money.payLeft 1 _ _ _ q60 (@HeckeWeil.Money.payRight 1 _ q79 q80 q60 (@HeckeWeil.Money.payLeaf 0 1 q60)))
   have q453 := HeckeWeil.Money.payScale 1 100 q451 (HeckeWeil.Money.scale 200 q13 + q449 + q450) q13 (@HeckeWeil.Money.payLeft 100 _ _ q450 q13 (@HeckeWeil.Money.payLeft 100 q80 _ q449 q13 (@HeckeWeil.Money.payLeaf 100 100 q13)))
   have q455 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q38) _ (HeckeWeil.Money.payLeaf 0 100 q37)
   have q456 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q13 + q449) _ q455
   have q457 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q37) _ (HeckeWeil.Money.payLeaf 100 100 q38)
   have q458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q13 + q449) _ q457
   have q460 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q13 + q449 + (HeckeWeil.Money.scale 200 q38 + HeckeWeil.Money.scale 0 q37))
   have q461 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q13) _ (HeckeWeil.Money.payLeaf 0 1 q60)
   have q462 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q38 + HeckeWeil.Money.scale 0 q37) _ q461
   have q468 := fun (q444 : q79 = q80) (q445 : q37 = q38) (q446 : 0 < q60) (q447 : q13 ≤ q37) => have q454 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q452 q453 (HeckeWeil.Money.weakenEq _ _ q444) :);
     have q459 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q456 q458 (HeckeWeil.Money.weakenEq _ _ q445) :); have q463 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q13 (@HeckeWeil.Money.payLeft 100 q80 _ q79 q13
     (@HeckeWeil.Money.payLeaf 100 100 q13))) (@HeckeWeil.Money.payRight 100 _ q450 _ q37 q455) q447 :); have q467 := (fun (q448 : q38 ≤ 0) => have q464 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q38 _
     (@HeckeWeil.Money.payRight 100 _ _ _ q38 q457) (@HeckeWeil.Money.payZero 100 _) q448) q463 :); have q465 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q460 q462 q446) q464 :);
     have q466 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q454 q459) q465 :); (HeckeWeil.Money.crash _ q466 :) :); (HeckeWeil.Money.refuteLe _ _ q467 :)
   let q488 := HeckeWeil.Money.scale 122880000 q83
   let q489 := HeckeWeil.Money.scale 128000000 q91
   let q490 := q488 + q489
   have q491 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 128000000 q89) _ (HeckeWeil.Money.payLeaf 128000000 128000000 q94)
   have q492 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q491
   have q493 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q490 _ q492)
   let q494 := HeckeWeil.Money.scale 128000000 q90
   let q495 := HeckeWeil.Money.scale 128000000 q88
   let q496 := q494 + q495
   let q497 := HeckeWeil.Money.scale 128000000 q93
   let q498 := HeckeWeil.Money.scale 128000000 q92
   let q499 := q498 + HeckeWeil.Money.scale 122880000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q500 := HeckeWeil.Money.scale 122880000 q82
   let q501 := q500 + HeckeWeil.Money.scale 122880000 q84
   let q502 := q501 + (HeckeWeil.Money.scale 122880000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q503 := q496 + (q497 + q499) + q502
   have q504 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q503 _ q493)
   have q505 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 256000000 q94) _ (HeckeWeil.Money.payLeaf 128000000 128000000 q89)
   have q506 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q505
   have q507 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q490 _ q506)
   have q509 := HeckeWeil.Money.payLeft _ _ _ q502 _ (@HeckeWeil.Money.payRight 128000000 _ _ q496 q93 (@HeckeWeil.Money.payLeft 128000000 _ q497 q499 q93 (@HeckeWeil.Money.payLeaf 0 128000000 q93)))
   let q510 := HeckeWeil.Money.scale 256000000 q89
   let q511 := HeckeWeil.Money.scale 256000000 q94 + q510
   let q512 := HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q511
   have q513 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + (q490 + q512)) _ q509
   have q514 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 128000000 _ q490 q512 q91 (@HeckeWeil.Money.payRight 128000000 _ q489 q488 q91
     (@HeckeWeil.Money.payLeaf 0 128000000 q91)))
   let q515 := q496 + (HeckeWeil.Money.scale 0 q93 + q499)
   let q516 := q515 + q502
   have q517 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q516 _ q514)
   let q519 := q488 + HeckeWeil.Money.scale 0 q91
   let q520 := q519 + q512
   have q521 := HeckeWeil.Money.payLeaf 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q522 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q521
   have q523 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) _ q522
   have q524 := HeckeWeil.Money.payLeft _ _ _ q516 _ (HeckeWeil.Money.payLeft _ _ _ q520 _ q523)
   let q525 := HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q520
   let q526 := q525 + q516
   have q527 := HeckeWeil.Money.payScale 122880000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q526
     (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q520 + q516) 1 q524
   have q528 := HeckeWeil.Money.payLeaf 122880000 122880000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1) _ q528
   have q530 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) _ q529
   have q531 := HeckeWeil.Money.payLeft _ _ _ q516 _ (HeckeWeil.Money.payLeft _ _ _ q520 _ q530)
   have q532 := HeckeWeil.Money.payScale 122880000 1 q526 (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 245760000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q520 + q516)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q531
   have q534 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q535 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q534
   have q536 := HeckeWeil.Money.payRight _ _ _ q515 _ (HeckeWeil.Money.payRight _ _ _ q501 _ q535)
   have q539 := HeckeWeil.Money.payLeaf 245760000 245760000 (Real.log 1)
   have q540 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q539
   have q541 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q540
   have q542 := HeckeWeil.Money.payLeft _ _ _ (q515 + (q501 + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q520 _ q541)
   have q544 := HeckeWeil.Money.payLeaf 0 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q545 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q544
   have q546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q545
   have q547 := HeckeWeil.Money.payRight _ _ _ q515 _ (HeckeWeil.Money.payRight _ _ _ q501 _ q546)
   let q548 := HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 491520000 (Real.log 1)) + q520
   let q549 := q515 + (q501 + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q550 := HeckeWeil.Money.payScale 122880000 1 (q548 + q549) (q548 + (q515 + (q501 + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q548 _ q547)
   have q551 := HeckeWeil.Money.payLeaf 0 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q552 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q551
   have q553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q552
   have q554 := HeckeWeil.Money.payRight _ _ _ q515 _ (HeckeWeil.Money.payRight _ _ _ q501 _ q553)
   have q555 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q550 (HeckeWeil.Money.payRight _ _ _ q548 _ q554)
   have q556 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 491520000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 122880000 q512 _ q519 _ (@HeckeWeil.Money.payLeft 122880000 _ _ q511 _
     (@HeckeWeil.Money.payLeaf 122880000 122880000 _)))
   let q558 := q519 + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q511)
   have q559 := HeckeWeil.Money.payLeaf 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q560 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 368640000 (Real.log 1)) _ q559
   have q561 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q560
   have q562 := HeckeWeil.Money.payLeft _ _ _ q549 _ (HeckeWeil.Money.payLeft _ _ _ q558 _ q561)
   let q563 := HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q558
   have q564 := HeckeWeil.Money.payScale 122880000 2 (q563 + q549) (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q558 + q549) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q562
   have q565 := HeckeWeil.Money.payLeaf 368640000 122880000 (Real.log 1)
   have q566 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q565
   have q567 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q566
   have q568 := HeckeWeil.Money.payLeft _ _ _ q549 _ (HeckeWeil.Money.payLeft _ _ _ q558 _ q567)
   have q569 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q551
   have q570 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q569
   have q571 := HeckeWeil.Money.payRight _ _ _ q515 _ (HeckeWeil.Money.payRight _ _ _ q501 _ q570)
   have q573 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 128000000 _ _ q510 q94 (HeckeWeil.Money.payLeaf 128000000 128000000 q94))
   have q574 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q519 _ q573)
   let q575 := q501 + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q576 := q515 + q575
   let q577 := HeckeWeil.Money.scale 128000000 q94
   let q578 := HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q577 + q510)
   let q579 := HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + (q519 + q578) + q576
   have q580 := HeckeWeil.Money.payScale 5120000 25 q579 (q563 + q576) q94 (HeckeWeil.Money.payLeft _ _ _ q576 _ q574)
   have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 5120000 q519 _ q578 q91 (@HeckeWeil.Money.payRight 5120000 _ _ q488 q91
     (@HeckeWeil.Money.payLeaf 0 5120000 q91)))
   let q582 := HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + (q488 + HeckeWeil.Money.scale 5120000 q91 + q578)
   have q583 := HeckeWeil.Money.payScale 5120000 1 q579 (q582 + q576) q91 (HeckeWeil.Money.payLeft _ _ _ q576 _ q581)
   have q585 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 128000000 q92)
   have q586 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q93) _ q585
   have q587 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payRight _ _ _ q496 _ q586)
   let q588 := HeckeWeil.Money.scale 0 q92
   have q589 := HeckeWeil.Money.payLeft _ _ _ (q588 + HeckeWeil.Money.scale 122880000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 128000000 q93)
   have q590 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payRight _ _ _ q496 _ q589)
   let q591 := q497 + (q588 + HeckeWeil.Money.scale 122880000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q592 := HeckeWeil.Money.payLeft _ _ _ q591 _ (@HeckeWeil.Money.payLeft 128000000 q494 _ q495 q90 (@HeckeWeil.Money.payLeaf 128000000 128000000 q90))
   have q593 := HeckeWeil.Money.payRight _ _ _ q582 _ (HeckeWeil.Money.payLeft _ _ _ q575 _ q592)
   have q594 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q582 _ q590) q593
   have q598 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q599 := HeckeWeil.Money.payLeft _ _ _ (q577 + q510) _ q598
   have q600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q83 + HeckeWeil.Money.scale 5120000 q91) _ q599
   have q601 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1))) _ q600
   let q602 := HeckeWeil.Money.scale 256000000 q90 + q495 + q591 + q575
   have q603 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5120000 q91) _ (HeckeWeil.Money.payLeaf 0 122880000 q83)
   have q604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q578 _ q603)
   have q605 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q602 _ q601) (HeckeWeil.Money.payLeft _ _ _ q602 _ q604)
   have q606 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q83) _ (HeckeWeil.Money.payLeaf 5120000 122880000 q91)
   have q607 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q577 + q510)) _ q606
   have q608 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1))) _ q607
   let q610 := HeckeWeil.Money.scale 0 q83 + q489
   have q611 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 128000000 _ q510 q577 q89 (HeckeWeil.Money.payLeaf 128000000 128000000 q89))
   have q612 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q610 _ q611)
   have q613 := HeckeWeil.Money.payLeft _ _ _ (q496 + q591 + q575) _ q612
   have q614 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q613 (@HeckeWeil.Money.payRight 128000000 _ q602 _ q90 (HeckeWeil.Money.payLeft _ _ _ q575 _ q592))
   have q615 := HeckeWeil.Money.payLeft _ _ _ q575 _ (@HeckeWeil.Money.payLeft 128000000 q496 _ q591 q88 (@HeckeWeil.Money.payRight 128000000 q495 _ q494 q88 (@HeckeWeil.Money.payLeaf 128000000 128000000 q88)))
   let q616 := HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q577 + HeckeWeil.Money.scale 128000000 q89)
   let q617 := q610 + q616
   let q618 := HeckeWeil.Money.scale 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q617
   let q620 := q494 + HeckeWeil.Money.scale 256000000 q88
   have q621 := HeckeWeil.Money.payLeaf 0 122880000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q622 := HeckeWeil.Money.payRight _ _ _ q497 _ (HeckeWeil.Money.payRight _ _ _ q588 _ q621)
   have q623 := HeckeWeil.Money.payLeft _ _ _ (q500 + q339 + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q620 _ q622)
   have q624 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 122880000 q339 _ q500 q84 (@HeckeWeil.Money.payLeaf 0 122880000 q84))
   have q625 := HeckeWeil.Money.payRight _ _ _ (q620 + q591) _ q624
   have q626 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q618 _ q623) (HeckeWeil.Money.payRight _ _ _ q618 _ q625)
   let q627 := q497 + (q588 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q628 := q620 + q627
   have q629 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 122880000 q500 _ q339 q82 (@HeckeWeil.Money.payLeaf 122880000 122880000 q82))
   have q630 := HeckeWeil.Money.payRight _ _ _ q618 _ (HeckeWeil.Money.payRight _ _ _ q628 _ q629)
   have q632 := HeckeWeil.Money.payLeaf 0 8516812800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1
   have q633 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q632
   have q634 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) _ q633
   let q635 := HeckeWeil.Money.scale 245760000 q82 + q339
   let q636 := q628 + (q635 + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q637 := HeckeWeil.Money.payLeft _ _ _ q636 _ (HeckeWeil.Money.payLeft _ _ _ q617 _ q634)
   let q638 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q617 + q636
   have q639 := HeckeWeil.Money.payScale 1228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306831116 6931 q638 (q618 + q636) 1 q637
   have q640 := HeckeWeil.Money.payLeaf 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068311160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q641 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 368640000 (Real.log 1)) _ q640
   have q642 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q641
   have q643 := HeckeWeil.Money.payLeft _ _ _ q636 _ (HeckeWeil.Money.payLeft _ _ _ q617 _ q642)
   let q644 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 24576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006136750320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q617 + q636
   have q645 := HeckeWeil.Money.payScale 1228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306831116 10000 q638 q644 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q643
   have q646 := HeckeWeil.Money.payLeaf 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068881790000 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003067868530000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q647 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 368640000 (Real.log 1)) _ q646
   have q648 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q647
   have q649 := HeckeWeil.Money.payLeft _ _ _ q636 _ (HeckeWeil.Money.payLeft _ _ _ q617 _ q648)
   let q650 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068881790000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q617 + q636
   have q651 := HeckeWeil.Money.payScale 1228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306786853 10000 q650 q644 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q649
   have q652 := HeckeWeil.Money.payLeaf 0 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1
   have q653 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q652
   have q654 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068881790000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) _ q653
   have q655 := HeckeWeil.Money.payLeft _ _ _ q636 _ (HeckeWeil.Money.payLeft _ _ _ q617 _ q654)
   let q656 := HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068881790000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q617 + q636
   have q657 := HeckeWeil.Money.payScale 1228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306786853 6932 q650 q656 1 q655
   have q660 := HeckeWeil.Money.payLeaf 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068311160000 570630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q661 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 368640000 (Real.log 1)) _ q660
   have q662 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q661
   have q663 := HeckeWeil.Money.payLeft _ _ _ q636 _ (HeckeWeil.Money.payLeft _ _ _ q617 _ q662)
   let q664 := HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068311160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q617
   let q665 := q664 + q636
   have q666 := HeckeWeil.Money.payScale 30000 19021 q665 q656 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q663
   have q667 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q544
   have q668 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q667
   have q669 := HeckeWeil.Money.payRight _ _ _ q628 _ (HeckeWeil.Money.payRight _ _ _ q635 _ q668)
   have q670 := HeckeWeil.Money.payScale 30000 4096 q665 (q664 + (q628 + (q635 + (HeckeWeil.Money.scale 245760000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q664 _ q669)
   have q671 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 q82) _ (HeckeWeil.Money.payLeaf 0 122880000 q84)
   have q672 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q671
   have q673 := HeckeWeil.Money.payRight _ _ _ q664 _ (HeckeWeil.Money.payRight _ _ _ q628 _ q672)
   have q676 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 q84) _ (HeckeWeil.Money.payLeaf 122880000 122880000 q82)
   have q677 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q676
   have q678 := HeckeWeil.Money.payRight _ _ _ q664 _ (HeckeWeil.Money.payRight _ _ _ q628 _ q677)
   have q679 := HeckeWeil.Money.payLeft _ _ _ q616 _ (@HeckeWeil.Money.payLeft 122880000 _ q488 q489 q83 (HeckeWeil.Money.payLeaf 0 122880000 q83))
   have q680 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068311160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1))) _ q679
   have q681 := HeckeWeil.Money.payLeft _ _ _ (q628 + q502) _ q680
   have q682 := HeckeWeil.Money.payLeft _ _ _ q627 _ (@HeckeWeil.Money.payRight 128000000 q495 _ q494 q88 (@HeckeWeil.Money.payLeaf 128000000 128000000 q88))
   let q683 := q490 + q616
   let q684 := HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068311160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q683
   have q685 := HeckeWeil.Money.payRight _ _ _ q684 _ (HeckeWeil.Money.payLeft _ _ _ q502 _ q682)
   have q686 := HeckeWeil.Money.payLeaf 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068311160000 128000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q687 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 368640000 (Real.log 1)) _ q686
   have q688 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q687
   let q689 := q496 + q627 + q502
   have q690 := HeckeWeil.Money.payLeft _ _ _ q689 _ (HeckeWeil.Money.payLeft _ _ _ q683 _ q688)
   let q691 := HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 368640000 (Real.log 1)) + q683
   have q692 := HeckeWeil.Money.payScale 128000000 1 (q684 + q689) (q691 + q689) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q690
   have q693 := HeckeWeil.Money.payLeft _ _ _ q502 _ (@HeckeWeil.Money.payRight 128000000 q627 _ q496 q92 (@HeckeWeil.Money.payRight 128000000 _ _ q497 q92 (@HeckeWeil.Money.payLeft 128000000 q588 q498 _ q92
     (HeckeWeil.Money.payLeaf 0 128000000 q92))))
   have q694 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q692 (HeckeWeil.Money.payRight _ _ _ q691 _ q693)
   have q695 := HeckeWeil.Money.payLeaf 245760000 122880000 (Real.log 1)
   have q696 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q695
   have q697 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q696
   let q698 := q496 + (q497 + (q498 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) + q502
   have q699 := HeckeWeil.Money.payLeft _ _ _ q698 _ (HeckeWeil.Money.payLeft _ _ _ q683 _ q697)
   have q700 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log 1)) _ q559
   have q701 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q700
   have q702 := HeckeWeil.Money.payLeft _ _ _ q698 _ (HeckeWeil.Money.payLeft _ _ _ q683 _ q701)
   let q703 := HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068684920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q683
   have q704 := HeckeWeil.Money.payScale 122880000 2 (HeckeWeil.Money.scale 8518041600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002126646464996 1 + HeckeWeil.Money.scale 122880000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003068439160000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q683 + q698) (q703 + q698) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q702
   have q705 := HeckeWeil.Money.payLeft _ _ _ q502 _ (@HeckeWeil.Money.payRight 122880000 _ _ q496 _ (@HeckeWeil.Money.payRight 122880000 _ q499 q497 _ (@HeckeWeil.Money.payRight 122880000 _ _ q498 _ q621)))
   have q706 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q704 (HeckeWeil.Money.payRight _ _ _ q703 _ q705)
   have q712 := fun (q469 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q470 : q82 ≤ q83) (q471 : q82 = Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q84) (q472 : q88 = q89 + q90) (q473 : q91 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q83) (q474 : q92 = q93 + q90) (q475 : q95 = q96) (q476 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q84) (q477 : HeckeWeil.Money.scale 19021 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q478 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q479 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q480 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q481 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q482 : Real.log 1 = 0) (q483 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q484 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q485 : q93 = q97) (q486 : q89 = q98) => have q508 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q504 (HeckeWeil.Money.payLeft _ _ _ q503 _ q507) (HeckeWeil.Money.flipEq _ _ q486) :); have q518 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q513 q517
     (HeckeWeil.Money.weakenEq _ _ q485) :); have q533 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q527 q532 (@HeckeWeil.Money.flipEq _ _ q484) :); have q537 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q531 (HeckeWeil.Money.payRight _ _ _ q525 _ q536)
     (@HeckeWeil.Money.flipEq _ _ q483) :); have q538 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q508 q518) (HeckeWeil.Money.stepLL _ _ _ q533 q537) :); have q543 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 245760000 _) q542 (HeckeWeil.Money.flipEq _ _ q482) :); have q557 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q555 (HeckeWeil.Money.payLeft _ _ _ q549 _ q556) (@HeckeWeil.Money.flipEq _ _ q479) :);
     have q572 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q564 q568) (HeckeWeil.Money.payRight _ _ _ q563 _ q571) (@HeckeWeil.Money.flipEq _ _ q478) :);
     have q584 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q580 q583 (HeckeWeil.Money.weakenEq _ _ q475) :); have q595 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q582 _ q587) q594
     (@HeckeWeil.Money.weakenEq q92 _ q474) :); have q596 := (HeckeWeil.Money.stepLL _ _ _ q572 (HeckeWeil.Money.stepLL _ _ _ q584 q595) :); have q597 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q543 q557) q596 :);
     have q609 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q605 (HeckeWeil.Money.payLeft _ _ _ q602 _ q608) (@HeckeWeil.Money.flipEq q91 _ q473) :); have q619 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q614 (HeckeWeil.Money.payRight _ _ _ q618 _ q615)
     (@HeckeWeil.Money.flipEq q88 _ q472) :); have q631 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q626 q630 (@HeckeWeil.Money.flipEq q82 _ q471) :); have q658 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q639 q645 q481)
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q651 q657 q480) :); have q659 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q609 q619) (HeckeWeil.Money.stepLT _ _ _ q631 q658) :); have q674 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 122880000 _ _ q664 _ (@HeckeWeil.Money.payRight 122880000 _ _ q628 _ (@HeckeWeil.Money.payRight 122880000 _ _ q635 _ q535))) q673 q476 :); have q675 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q666 q670 q477) q674 :); have q711 := (fun (q487 : q88 ≤ q99) => have q707 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q685 q694 q487)
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q699 q706 q469) :); have q708 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q678 q681 q470) q707 :); have q709 := (HeckeWeil.Money.stepTL _ _ _ q659
     (HeckeWeil.Money.stepLL _ _ _ q675 q708) :); have q710 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q538 q597) q709 :); (HeckeWeil.Money.crash _ q710 :) :); (HeckeWeil.Money.refuteLe _ _ q711 :)
   have q719 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q6) _ (HeckeWeil.Money.payLeaf 1 1 q11)
   have q720 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q12 + (HeckeWeil.Money.scale 1 q87 + q101)) _ q719
   have q721 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payLeaf 1 1 q6)
   have q722 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q12 + (HeckeWeil.Money.scale 1 q87 + q101)) _ q721
   let q724 := q103 + HeckeWeil.Money.scale 2 q6
   have q725 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q12) _ (@HeckeWeil.Money.payLeft 1 _ _ q101 q87 (@HeckeWeil.Money.payLeaf 0 1 q87))
   let q727 := q103 + HeckeWeil.Money.scale 1 q6
   let q728 := HeckeWeil.Money.scale 1 q12
   let q729 := HeckeWeil.Money.scale 0 q87
   have q730 := HeckeWeil.Money.payRight _ _ _ q729 _ (HeckeWeil.Money.payLeaf 2 1 q72)
   have q731 := HeckeWeil.Money.payRight _ _ _ q727 _ (HeckeWeil.Money.payRight _ _ _ q728 _ q730)
   have q734 := HeckeWeil.Money.payRight _ _ _ q727 _ (@HeckeWeil.Money.payRight 1 _ _ q728 q72 (@HeckeWeil.Money.payRight 1 _ _ q729 q72 (@HeckeWeil.Money.payLeaf 3 1 q72)))
   have q736 := HeckeWeil.Money.payRight _ _ _ q727 _ (@HeckeWeil.Money.payRight 2 _ _ q728 q72 (@HeckeWeil.Money.payRight 2 q101 _ q729 q72 (@HeckeWeil.Money.payLeaf 2 2 q72)))
   have q737 := HeckeWeil.Money.payScale 1 2 (q727 + (q728 + (q729 + q101))) (q727 + (q728 + (q729 + HeckeWeil.Money.scale 4 q72))) q72 q736
   have q738 := HeckeWeil.Money.payRight _ _ _ q727 _ (@HeckeWeil.Money.payRight 1 _ _ q728 q87 (@HeckeWeil.Money.payLeft 1 q729 _ q101 q87 (@HeckeWeil.Money.payLeaf 0 1 q87)))
   have q742 := fun (q713 : q12 = q12) (q714 : q87 < q12) (q715 : q6 ≤ q72) (q716 : 0 < q72) (q717 : q101 < q87) => have q723 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q12 (@HeckeWeil.Money.payLeft 1 _ _ _ q12
     (@HeckeWeil.Money.payLeaf 0 1 q12))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q720 q722) (HeckeWeil.Money.weakenEq _ _ q713) :); have q726 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q724 _ q725)
     (@HeckeWeil.Money.payRight 1 _ _ q724 q12 (@HeckeWeil.Money.payLeft 1 _ _ _ q12 (@HeckeWeil.Money.payLeaf 0 1 q12))) q714 :); have q732 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q724 _ q6 q721) q731 q715 :);
     have q733 := (HeckeWeil.Money.stepLT _ _ _ q723 (HeckeWeil.Money.stepTL _ _ _ q726 q732) :); have q735 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) q734 q716 :); have q741 := (fun (q718 : q11 ≤ 0) =>
     have q739 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q737 q738 q717) (@HeckeWeil.Money.payLe 1 _ _ _ q11 _ (@HeckeWeil.Money.payLeft 1 _ q727 _ q11 q719) (@HeckeWeil.Money.payZero 1 _) q718) :);
     have q740 := (HeckeWeil.Money.stepTT _ _ _ q733 (HeckeWeil.Money.stepTT _ _ _ q735 q739) :); (HeckeWeil.Money.crash _ q740 :) :); (HeckeWeil.Money.refuteLe _ _ q741 :)
   have q748 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q6) _ (HeckeWeil.Money.payLeaf 2 2 q11)
   have q749 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q12 + (HeckeWeil.Money.scale 2 q87 + q101)) _ q748
   have q750 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q11) _ (HeckeWeil.Money.payLeaf 2 2 q6)
   have q751 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q12 + (HeckeWeil.Money.scale 2 q87 + q101)) _ q750
   have q753 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q12) _ (@HeckeWeil.Money.payLeft 2 q729 _ q101 q87 (@HeckeWeil.Money.payLeaf 0 2 q87))
   have q754 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q11 + HeckeWeil.Money.scale 4 q6) _ q753
   let q756 := HeckeWeil.Money.scale 4 q11 + HeckeWeil.Money.scale 2 q6
   have q757 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q12) _ (@HeckeWeil.Money.payRight 2 q101 _ q729 q72 (@HeckeWeil.Money.payLeaf 2 2 q72))
   have q759 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q12) _ (@HeckeWeil.Money.payLeft 1 q729 _ q101 q87 (@HeckeWeil.Money.payLeaf 0 1 q87))
   have q761 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q12) _ (@HeckeWeil.Money.payLeft 1 _ _ q101 q87 (@HeckeWeil.Money.payLeaf 1 1 q87))
   have q766 := fun (q743 : q12 = q12) (q744 : q87 < q12) (q745 : q6 ≤ q72) (q746 : q101 < q87) => have q752 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q724 q12 (@HeckeWeil.Money.payLeft 2 _ _ _ q12
     (@HeckeWeil.Money.payLeaf 0 2 q12))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q749 q751) (HeckeWeil.Money.weakenEq _ _ q743) :); have q755 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q754 (@HeckeWeil.Money.payRight 2 _ _ _ q12
     (@HeckeWeil.Money.payLeft 2 _ _ _ q12 (@HeckeWeil.Money.payLeaf 0 2 q12))) q744 :); have q758 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ q6 q750) (HeckeWeil.Money.payRight _ _ _ q756 _ q757) q745 :);
     have q760 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q72 (HeckeWeil.Money.payRight _ _ _ q756 _ q757)) (HeckeWeil.Money.payRight _ _ _ q756 _ q759) q746 :); have q765 := (fun (q747 : q103 < q87) =>
     have q762 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q11 (@HeckeWeil.Money.payLeft 2 q724 q756 _ q11 q748)) (HeckeWeil.Money.payRight _ _ _ q724 _ q761) q747 :);
     have q763 := (HeckeWeil.Money.stepLT _ _ _ q758 (HeckeWeil.Money.stepTT _ _ _ q760 q762) :); have q764 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q752 q755) q763 :); (HeckeWeil.Money.crash _ q764 :) :);
     (HeckeWeil.Money.refuteLt _ _ q765 :)
   have q771 := fun (q767 : 0 ≤ q66) => have q770 := (fun (q768 : q60 < 0) => have q769 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame q60) q768 :); (HeckeWeil.Money.absurdLt _ _ q769 q767 :) :);
     (HeckeWeil.Money.refuteLt _ _ q770 :)
   have q777 := fun (q772 : 0 ≤ q72) (q773 : 0 < q8) => have q776 := (fun (q774 : q66 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q774 q773) q772 :); (HeckeWeil.Money.refuteLt _ _ q776 :)
   have q778 := @dist_nonneg (Flag c) ((instFlagsF (Cut c)).toWBTCone.toPseudoMetricSpace) Z (work c N Z)
   have q779 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q60 (@HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ (@HeckeWeil.Money.NormLemma.rr q13) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q13 _))
   have q780 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q779
   have q781 := HeckeWeil.Money.NormLemma.tr _ _ _ q780 (HeckeWeil.Money.NormLemma.ticomm q8 q66)
   let q782 := q13 * 100
   have q783 := HeckeWeil.Money.NormLemma.tr _ (q8 * q782⁻¹) _ (HeckeWeil.Money.Translate.rdiv q8 (L u)) q781
   have q784 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q783
   have q785 := HeckeWeil.Money.Translate.yes _ _ q784 (@work_move qi1 qi2 u d c _ qi4 Z)
   have q786 := HeckeWeil.Money.protectCut _ q777 (HeckeWeil.Money.stepLL _ _ _ q778 q785) (HeckeWeil.Money.DB.sqrtP _ (scale_pos c.q))
   have q787 := HeckeWeil.Money.DB.rpQ _ 0 9 (HeckeWeil.Money.protectCut _ q771 q786)
   have q788 := HeckeWeil.Money.DB.rpQ _ 0 24 (HeckeWeil.Money.protectCut _ q771 q786)
   have q789 := HeckeWeil.Money.stepTL _ _ _ q52 (HeckeWeil.Money.flipEq _ _ q55)
   have q790 := HeckeWeil.Money.DB.logPosLe _ _ q789 (HeckeWeil.Money.weakenEq _ _ q55)
   have q791 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.relax _ _ (scale_pos c.q))
   have q792 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q793 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q11 2) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q11 q11 _ _ (@HeckeWeil.Money.NormLemma.rr q11)
     (@HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q11 1))
   have q794 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
   have q795 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q796 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q797 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q798 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q796 q797
   have q799 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q795 q798)
   have q800 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q799) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q801 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q800
   have q802 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
   have q803 := HeckeWeil.Money.NormLemma.tr _ _ _ q794 (HeckeWeil.Money.NormLemma.tr _ _ _ q801 q802)
   have q804 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q803
   have q805 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q782 _ q60 (@HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ (@HeckeWeil.Money.NormLemma.rr q13) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q13 _)) q804
   have q806 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q805)
   have q807 := HeckeWeil.Money.NormLemma.tr _ _ _ q806 (HeckeWeil.Money.NormLemma.ticomm q7 q125)
   have q808 := HeckeWeil.Money.Translate.rdiv q7 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)
   have q809 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q7 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q782 0.1))) _ q808 q807
   have q810 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q793 q809) (@close qi1 qi2 _ _ _ _ _ qi3 _ qi4 _ _ h)
   have q811 := HeckeWeil.Money.Translate.rdiv (Nat.cast 4) ((10 ^ 2 : ℝ) :)
   have q812 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q813 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q814 := HeckeWeil.Money.NormLemma.tr _ _ _ q813 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
   have q815 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q812 q814)
   have q816 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q815) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
   have q817 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q816
   have q818 := HeckeWeil.Money.NormLemma.qp_mul 3 0 0 99 0 24 rfl
   have q819 := HeckeWeil.Money.NormLemma.tr _ _ _ q811 (HeckeWeil.Money.NormLemma.tr _ _ _ q817 q818)
   have q820 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 4 2) q819
   have q821 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q782 _ q60 (@HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ (@HeckeWeil.Money.NormLemma.rr q13) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q13 _)) q820
   have q822 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q821)
   have q823 := HeckeWeil.Money.NormLemma.tr _ _ _ q822 (HeckeWeil.Money.NormLemma.ticomm q8 q86)
   have q824 := HeckeWeil.Money.Translate.rdiv q8 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)
   have q825 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q8 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q782 0.04))) _ q824 q823
   have q826 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q12) q825
   have q828 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q832 := fun (q10 : @Not (@LE.le ℝ _ q12 (@HDiv.hDiv ℝ ℝ ℝ _ q8 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)))) => have q827 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q826 q10) :);
     have q829 := (HeckeWeil.Money.protectCut _ q443 (HeckeWeil.Money.protectCut _ q468) (HeckeWeil.Money.protectCut _ q712) (HeckeWeil.Money.protectCut _ q742) (HeckeWeil.Money.protectCut _ q766) (@HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q14 2) HeckeWeil.Money.DB.onePos q25) q57 q787 q788 q790 q791 (HeckeWeil.Money.DB.rpLog _ _ _ q50 q51) (HeckeWeil.Money.DB.sqrtP _ (scale_pos c.q))
     (@HeckeWeil.Money.DB.logPosLe _ q32 (@Real.exp_pos _) q34) q792 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
     (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (scale_pos c.q) q785 q810 q827 (@Real.log_exp _) q828 (Real.log_inv q60) (Real.log_inv q107)
     (HeckeWeil.Money.DB.powLog q11 2) (HeckeWeil.Money.NormLemma.rr q12) (Real.sqrt_nonneg q7) (Real.log_inv q85) (HeckeWeil.Money.DB.mulScale 99 0 q13) :); have q830 := (HeckeWeil.Money.protectCut _ q77 q829 (HeckeWeil.Money.DB.sqrtP _
     (scale_pos c.q)) :); have q831 := (HeckeWeil.Money.protectCut _ q64 (HeckeWeil.Money.protectCut _ q70 q830) :); (HeckeWeil.Money.badPair _ _ q58 q831 :)
   exact LE.le.trans q4 (Eq.mpr (id q9) (Classical.byContradiction q832)))

lemma Primer.signal_base (h : c.Primer w J N Y Z) :
    scale c.q / (u.Y : ℝ)^3 ≤ pair (c.baseFlag N Z) (c.showFlag c.signal) := by
  let x := c.S.meter.f u.base c.l.y
  have r := c.l.y.balanced
  have sc : c.signal = dil (√u.h / √u.g) x := by
    unfold signal x Meter.f
    rw [dil_dil (by positivity) u.base.ratio_pos.le]
    congr 1
    unfold Param.ratio
    have := u.h_pos
    have := u.g_pos
    field_simp
  rw [sc, c.show_dil, pair_dil_right (by positivity)]
  let R := c.P.route (permV d c.l) (clip Y (-C0) C0)
  have sz : size (c.showFlag x) ≤ u.Y * √(scale c.q) := by
    have : size x ^ 2 = u.g / u.h := by
      unfold x
      rw [c.S.meter.size_f_sq _ r, c.S.rate_state, one_mul]
      rfl
    rw [c.size_show, actSlot_width]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _
     let q2 := scale c.q
     have q3 := @FS.states._proof_1 (ActDataV.script d) qi1 c.S.toFS
     have q4 := @FS.State._proof_1 (ActDataV.script d) qi1 c.S.toFS qi2
     let q5 : ℝ := Nat.cast u.Y
     let q6 := √q2
     have q7 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.base.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q8 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q9 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q7 q8)
     let q10 := Real.log (Nat.cast (Param.r u.base))
     have q11 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)
     have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ q11
     have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q12
     have q14 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))
     have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)) _ q14
     have q16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q15
     have q17 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q18 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
     have q20 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q18 q19) (Param.r_eq u.base)
     have q21 := HeckeWeil.Money.DB.logPosLe _ _ q17 (HeckeWeil.Money.flipEq _ _ q20)
     have q22 := HeckeWeil.Money.payLe _ _ _ _ _ _ q16 (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q21
     have q23 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q13 q16 q9) q22
     let q25 := q10⁻¹
     have q29 := fun (q24 : q25 < 0) => have q28 := (fun (q26 : 0 ≤ q10) => have q27 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q10) q26 :); (HeckeWeil.Money.absurdLe _ _ q27 q24 :) :); (HeckeWeil.Money.refuteLe _ _ q28 :)
     let q31 := q25 * g u
     have q36 := fun (q30 : 0 < q31) (q32 : g u ≤ 0) => have q35 := (fun (q33 : 0 ≤ q25) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q33 q32) q30 :); (HeckeWeil.Money.refuteLe _ _ q35 :)
     let q38 := size (Meter.f c.S.meter u.base (Reg.apply c.l.y))
     let q39 := HeckeWeil.Money.NormLemma.qp 0 9 * q2
     let q40 := √q39
     let q41 := q38 * q40
     have q46 := fun (q37 : 0 < q41) (q42 : 0 ≤ q40) => have q45 := (fun (q43 : q38 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q43 q42) q37 :); (HeckeWeil.Money.refuteLe _ _ q45 :)
     have q47 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q5)
     have q48 := HeckeWeil.Money.DB.mulNN _ _ (Real.sqrt_nonneg q2) q47
     have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q50 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
     have q51 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q52 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q53 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have q54 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q52 q53
     have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q51 q54)
     have q56 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q55) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have q57 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q56
     have q58 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
     have q59 := HeckeWeil.Money.NormLemma.tr _ _ _ q50 (HeckeWeil.Money.NormLemma.tr _ _ _ q57 q58)
     have q60 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q59
     have q61 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q60
     have q62 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
     have q63 := HeckeWeil.Money.NormLemma.co Real.sqrt _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q61 q62)
     have q64 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q63 (HeckeWeil.Money.NormLemma.rr q38)
     have q65 := HeckeWeil.Money.NormLemma.tr _ _ _ q64 (HeckeWeil.Money.NormLemma.ticomm q40 q38)
     have q66 := HeckeWeil.Money.Translate.r_le _ _ _ _ q65 (HeckeWeil.Money.NormLemma.ticomm q5 q6)
     have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q38 2) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q38 q38 _ _ (HeckeWeil.Money.NormLemma.rr q38)
       (@HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q38 1))
     have q70 := HeckeWeil.Money.Translate.rdiv (g u) (ParamV.h u)
     have q71 := HeckeWeil.Money.NormLemma.tr _ (g u * q25) _ q70 (HeckeWeil.Money.NormLemma.ticomm (g u) q25)
     have q72 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_eq _ _ _ _ q69 q71) this
     let q75 := Real.log q31
     let q76 := Real.log q25
     let q77 := Real.log (g u)
     let q79 := Real.log (q38 ^ 2)
     let q81 := Real.log q40
     let q82 := Real.log q39
     let q84 := Real.log (q6 * q5)
     let q85 := Real.log q41
     let q87 := Real.log q6
     let q88 := Real.log q5
     let q90 := Real.log q2
     let q93 := Real.log q38
     let q95 := Real.log (Nat.cast (steps u))
     let q97 := Nat.cast (steps u) * q10
     let q108 := Real.log q10
     let q111 := HeckeWeil.Money.scale 20480000 q108
     let q112 := HeckeWeil.Money.scale 20480000 q76
     let q113 := HeckeWeil.Money.scale 20480000 q75
     let q114 := q111 + (q112 + q113)
     let q115 := HeckeWeil.Money.scale 40960000 q85
     let q116 := HeckeWeil.Money.scale 20480000 q79
     have q117 := HeckeWeil.Money.payLeft _ _ _ q116 _ (HeckeWeil.Money.payLeaf 0 40960000 q93)
     have q118 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q115 _ q117)
     let q119 := Real.log q97
     let q120 := HeckeWeil.Money.scale 20480000 q119
     let q121 := HeckeWeil.Money.scale 20480000 q95
     let q122 := q121 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
     let q123 := HeckeWeil.Money.scale 20480000 q77 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q120) + q122
     let q124 := HeckeWeil.Money.scale 40960000 q87
     let q125 := HeckeWeil.Money.scale 20480000 (Real.log 1) + q124
     let q126 := HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125
     let q127 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q126
     let q128 := HeckeWeil.Money.scale 20480000 q90
     let q129 := HeckeWeil.Money.scale 40960000 q84
     let q130 := q129 + HeckeWeil.Money.scale 40960000 q88
     let q131 := q128 + q130
     let q132 := HeckeWeil.Money.scale 20480000 q82
     let q133 := HeckeWeil.Money.scale 40960000 q81
     let q134 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + q133
     let q135 := q132 + q134
     let q136 := q131 + q135
     let q137 := q127 + q136
     have q138 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q118)
     let q139 := HeckeWeil.Money.scale 0 q93
     let q140 := HeckeWeil.Money.scale 40960000 q93
     let q141 := q115 + (q140 + q116)
     let q142 := q141 + q114
     let q143 := q142 + q123
     have q144 := HeckeWeil.Money.payScale 20480000 2 (q137 + (q115 + (q139 + q116) + q114 + q123)) (q137 + q143) q93 q138
     have q145 := HeckeWeil.Money.payLeft _ _ _ q114 _ (@HeckeWeil.Money.payRight 20480000 _ _ q115 q79 (@HeckeWeil.Money.payRight 20480000 q116 _ q139 q79 (@HeckeWeil.Money.payLeaf 20480000 20480000 q79)))
     have q146 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q145)
     let q148 := HeckeWeil.Money.scale 40960000 q79
     let q149 := q115 + (q139 + q148)
     have q150 := HeckeWeil.Money.payRight _ _ _ q149 _ (@HeckeWeil.Money.payRight 20480000 _ _ q111 q76 (@HeckeWeil.Money.payLeft 20480000 _ q112 q113 q76 (@HeckeWeil.Money.payLeaf 0 20480000 q76)))
     have q151 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q150)
     have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q76 + q113) _ (HeckeWeil.Money.payLeaf 0 20480000 q108)
     have q153 := HeckeWeil.Money.payLeft _ _ _ q123 _ (HeckeWeil.Money.payRight _ _ _ q149 _ q152)
     have q154 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q137 _ q153)
     have q156 := HeckeWeil.Money.payLeaf 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q157 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q156
     have q158 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q126 _ q157)
     let q159 := HeckeWeil.Money.scale 0 q108 + (HeckeWeil.Money.scale 0 q76 + q113)
     let q160 := q149 + q159
     let q161 := q160 + q123
     let q162 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q126
     let q163 := q162 + q136
     let q164 := q163 + q161
     have q165 := HeckeWeil.Money.payScale 20480000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q164 (q137 + q161) 1 (HeckeWeil.Money.payLeft _ _ _ q161 _ q158)
     have q166 := HeckeWeil.Money.payLeaf 20480000 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1) _ q166
     have q168 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q126 _ q167)
     have q169 := HeckeWeil.Money.payScale 20480000 1 q164 (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q126 + q136 + q161)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q161 _ q168)
     have q171 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q77) _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q171)
     have q173 := HeckeWeil.Money.payRight _ _ _ q160 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q172)
     have q175 := HeckeWeil.Money.payLeft _ _ _ q124 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
     have q176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q175
     have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q176
     let q178 := HeckeWeil.Money.scale 20480000 q77 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q120)
     let q179 := q160 + (q178 + q122)
     have q180 := HeckeWeil.Money.payLeft _ _ _ q179 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q177)
     have q184 := HeckeWeil.Money.payRight _ _ _ q131 _ (@HeckeWeil.Money.payRight 20480000 _ q134 q132 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q133 _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
     have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471583960000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q124))) _ q184
     have q186 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
     have q187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q186
     have q188 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q187)
     let q189 := q131 + (q132 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + q133))
     have q190 := HeckeWeil.Money.payRight _ _ _ (q162 + q189) _ (HeckeWeil.Money.payRight _ _ _ q160 _ q188)
     have q191 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ q179 _ (@HeckeWeil.Money.payLeft 20480000 _ q162 _ _ q177)) (HeckeWeil.Money.payNeg _ _ _ _ q190)
     have q193 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q193
     have q195 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q194)
     let q196 := HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125
     let q197 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q196
     let q198 := q197 + q189
     have q199 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q195)
     let q200 := q160 + (q178 + (q121 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have q201 := HeckeWeil.Money.payScale 20480000 1 (q198 + (q160 + (q178 + (q121 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))
       (q198 + q200) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q199
     have q202 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471563480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q202)
     have q204 := HeckeWeil.Money.payLeft _ _ _ q200 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q203)
     have q205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q186
     have q206 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q205)
     have q207 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q206)
     let q209 := q121 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
     let q210 := q178 + q209
     have q211 := HeckeWeil.Money.payLeft _ _ _ q210 _ (@HeckeWeil.Money.payLeft 40960000 _ q149 q159 q85 (@HeckeWeil.Money.payLeft 40960000 _ q115 _ q85 (@HeckeWeil.Money.payLeaf 0 40960000 q85)))
     have q212 := HeckeWeil.Money.payLeft _ _ _ q148 _ (HeckeWeil.Money.payLeaf 0 40960000 q93)
     have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q85) _ q212
     have q214 := HeckeWeil.Money.payLeft _ _ _ q210 _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q213)
     have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q81)
     have q216 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q215)
     let q217 := HeckeWeil.Money.scale 0 q85 + (q140 + q148)
     let q218 := q217 + q159 + q210
     have q219 := HeckeWeil.Money.payLeft _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q216)
     have q220 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q198 _ q214) q219
     have q223 := HeckeWeil.Money.payLeft _ _ _ q130 _ (HeckeWeil.Money.payLeaf 0 20480000 q90)
     let q224 := HeckeWeil.Money.scale 81920000 q81
     have q225 := HeckeWeil.Money.payLeft _ _ _ (q132 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + q224)) _ q223
     have q226 := HeckeWeil.Money.payLeft _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q225)
     have q227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q87)
     have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q227
     have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q228
     let q230 := HeckeWeil.Money.scale 0 q90 + q130
     let q231 := q230 + (q132 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + q224))
     have q232 := HeckeWeil.Money.payLeft _ _ _ q218 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q229)
     let q233 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471563480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 20480000 (Real.log 1) + HeckeWeil.Money.scale 81920000 q87))
     have q234 := HeckeWeil.Money.payScale 20480000 2 (q197 + q231 + q218) (q233 + q231 + q218) q87 q232
     have q236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + q224) _ (HeckeWeil.Money.payLeaf 0 20480000 q82)
     have q237 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payRight _ _ _ q230 _ q236)
     have q238 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
     let q239 := HeckeWeil.Money.scale 0 q82
     have q240 := HeckeWeil.Money.payRight _ _ _ q239 _ (HeckeWeil.Money.payLeft _ _ _ q224 _ q238)
     have q241 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payRight _ _ _ q230 _ q240)
     have q242 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q218 _ q241) (@HeckeWeil.Money.payLeft 20480000 _ _ q218 q90 (@HeckeWeil.Money.payRight 20480000 _ _ q233 q90
       (@HeckeWeil.Money.payLeft 20480000 q230 q131 _ q90 q223)))
     let q244 := q239 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + q224)
     have q245 := HeckeWeil.Money.payLeft _ _ _ q244 _ (@HeckeWeil.Money.payRight 40960000 _ q130 q128 q88 (@HeckeWeil.Money.payRight 40960000 _ _ q129 q88 (@HeckeWeil.Money.payLeaf 0 40960000 q88)))
     have q246 := HeckeWeil.Money.payLeft _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q245)
     have q247 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ q218 q87 (@HeckeWeil.Money.payLeft 40960000 q197 q233 _ q87 q229)) q246
     have q248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q88) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q84)
     have q249 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payRight _ _ _ q128 _ q248)
     have q250 := HeckeWeil.Money.payLeft _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q249)
     let q254 := q128 + (HeckeWeil.Money.scale 81920000 q84 + HeckeWeil.Money.scale 0 q88)
     have q255 := HeckeWeil.Money.payRight _ _ _ q254 _ (@HeckeWeil.Money.payRight 40960000 q134 _ q239 q81 (@HeckeWeil.Money.payRight 40960000 q133 q224 _ q81 (HeckeWeil.Money.payLeaf 40960000 40960000 q81)))
     have q256 := HeckeWeil.Money.payLeft _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q255)
     have q257 := HeckeWeil.Money.payScale 20480000 2 (q197 + (q254 + (q239 + q134)) + q218) (q197 + (q254 + q244) + q218) q81 q256
     have q258 := HeckeWeil.Money.payLeft _ _ _ q218 _ (@HeckeWeil.Money.payRight 20480000 _ _ q197 q82 (@HeckeWeil.Money.payRight 20480000 _ q135 q254 q82 (@HeckeWeil.Money.payLeft 20480000 q239 q132 q134 q82
       (HeckeWeil.Money.payLeaf 0 20480000 q82))))
     have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q76) _ (HeckeWeil.Money.payLeaf 0 20480000 q75)
     have q261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q108) _ q260
     have q262 := HeckeWeil.Money.payLeft _ _ _ q210 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q261)
     let q263 := q254 + q135
     let q264 := q197 + q263
     have q265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q75) _ (HeckeWeil.Money.payLeaf 0 20480000 q76)
     have q266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q108) _ q265
     have q267 := HeckeWeil.Money.payLeft _ _ _ q210 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q266)
     let q268 := q112 + HeckeWeil.Money.scale 0 q75
     let q269 := q217 + (HeckeWeil.Money.scale 0 q108 + q268)
     have q270 := HeckeWeil.Money.payRight _ _ _ q269 _ (@HeckeWeil.Money.payLeft 20480000 q178 _ q209 q77 (@HeckeWeil.Money.payLeft 20480000 _ _ _ q77 (@HeckeWeil.Money.payLeaf 20480000 20480000 q77)))
     have q271 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q264 _ q267) (HeckeWeil.Money.payRight _ _ _ q264 _ q270)
     have q273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (HeckeWeil.Money.payLeaf 0 20480000 q119)
     have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q77) _ q273
     have q275 := HeckeWeil.Money.payRight _ _ _ q269 _ (HeckeWeil.Money.payLeft _ _ _ q209 _ q274)
     let q276 := HeckeWeil.Money.scale 0 q119
     let q277 := HeckeWeil.Money.scale 40960000 q77 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q276)
     have q278 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _
       (HeckeWeil.Money.payLeaf 20480000 20480000 q95)
     have q279 := HeckeWeil.Money.payRight _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q277 _ q278)
     let q280 := q277 + (HeckeWeil.Money.scale 40960000 q95 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q281 := HeckeWeil.Money.payLeft _ _ _ q280 _ (@HeckeWeil.Money.payRight 20480000 _ _ q217 q108 (@HeckeWeil.Money.payLeft 20480000 _ q111 q268 q108 (HeckeWeil.Money.payLeaf 0 20480000 q108)))
     have q282 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q264 _ q279) (HeckeWeil.Money.payRight _ _ _ q264 _ q281)
     have q284 := HeckeWeil.Money.payLeaf 0 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1
     have q285 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q284
     have q286 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q285)
     let q287 := q111 + q268
     let q288 := q217 + q287
     let q289 := q288 + q280
     let q290 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q196 + q263 + q289
     have q291 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047158396 6931 q290 (q264 + q289) 1 (HeckeWeil.Money.payLeft _ _ _ q289 _ q286)
     have q292 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471563480000 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471583960000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q292)
     have q294 := HeckeWeil.Money.payLeft _ _ _ q289 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q293)
     let q295 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000943147440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125) + q263 + q289
     have q296 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047158396 10000 q290 q295 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q294
     have q297 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471631510000 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471515930000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q297)
     have q299 := HeckeWeil.Money.payLeft _ _ _ q289 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q298)
     let q300 := HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125
     let q301 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q300 + q263 + q289
     have q302 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047151593 10000 q301 q295 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q299
     have q303 := HeckeWeil.Money.payLeaf 0 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1
     have q304 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q303
     have q305 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q300 _ q304)
     let q306 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q300 + q263 + q289
     have q307 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047151593 6932 q301 q306 1 (HeckeWeil.Money.payLeft _ _ _ q289 _ q305)
     have q310 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471583960000 47550000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326854842676 1 + HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q310)
     have q312 := HeckeWeil.Money.payLeft _ _ _ q289 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q311)
     let q313 := q127 + q263
     let q314 := q313 + q289
     have q315 := HeckeWeil.Money.payScale 5000 9510 q314 q306 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q312
     have q316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q193
     have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q95) _ q316
     have q318 := HeckeWeil.Money.payRight _ _ _ q288 _ (HeckeWeil.Money.payRight _ _ _ q277 _ q317)
     let q319 := HeckeWeil.Money.scale 40960000 q95 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
     have q320 := HeckeWeil.Money.payScale 5000 4096 q314 (q313 + (q288 + (q277 + q319))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q313 _ q318)
     have q321 := HeckeWeil.Money.payRight _ _ _ q288 _ (@HeckeWeil.Money.payLeft 20480000 _ q277 q319 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ q276 _ q171)))
     have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 q84) _ (HeckeWeil.Money.payLeaf 0 20480000 q88)
     have q323 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q128 _ q322)
     let q324 := HeckeWeil.Money.scale 40960000 q77 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q276) + q319
     let q325 := q288 + q324
     have q326 := HeckeWeil.Money.payLeft _ _ _ q325 _ (HeckeWeil.Money.payRight _ _ _ q127 _ q323)
     have q328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q88) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q84)
     have q329 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q128 _ q328)
     have q330 := HeckeWeil.Money.payLeft _ _ _ q325 _ (HeckeWeil.Money.payRight _ _ _ q127 _ q329)
     have q331 := HeckeWeil.Money.payLeft _ _ _ q324 _ (@HeckeWeil.Money.payLeft 40960000 q217 _ q287 q85 (@HeckeWeil.Money.payLeft 40960000 _ q115 _ q85 (@HeckeWeil.Money.payLeaf 0 40960000 q85)))
     let q332 := q127 + (q128 + (q129 + HeckeWeil.Money.scale 20480000 q88) + q135)
     have q335 := HeckeWeil.Money.payLeft _ _ _ q287 _ (@HeckeWeil.Money.payRight 20480000 _ _ q115 q79 (@HeckeWeil.Money.payRight 20480000 q116 q148 q140 q79 (@HeckeWeil.Money.payLeaf 20480000 20480000 q79)))
     have q336 := HeckeWeil.Money.payRight _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q324 _ q335)
     have q337 := HeckeWeil.Money.payRight _ _ _ q141 _ (@HeckeWeil.Money.payRight 20480000 q268 _ q111 q75 (@HeckeWeil.Money.payRight 20480000 _ q113 q112 q75 (HeckeWeil.Money.payLeaf 0 20480000 q75)))
     have q338 := HeckeWeil.Money.payRight _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q324 _ q337)
     have q339 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q276) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q77)
     have q340 := HeckeWeil.Money.payRight _ _ _ q142 _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q339)
     have q341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (HeckeWeil.Money.payLeaf 0 20480000 q119)
     have q342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q77) _ q341
     have q343 := HeckeWeil.Money.payRight _ _ _ q142 _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q342)
     have q345 := HeckeWeil.Money.payRight _ _ _ q332 _ (@HeckeWeil.Money.payRight 20480000 q123 _ q142 q95 (@HeckeWeil.Money.payRight 20480000 q122 q319 _ q95 (@HeckeWeil.Money.payLeft 20480000 q121 _ _ q95
       (HeckeWeil.Money.payLeaf 20480000 20480000 q95))))
     have q346 := HeckeWeil.Money.payLeft _ _ _ q135 _ (@HeckeWeil.Money.payRight 20480000 _ q130 q128 q88 (@HeckeWeil.Money.payRight 20480000 _ _ q129 q88 (@HeckeWeil.Money.payLeaf 20480000 20480000 q88)))
     have q347 := HeckeWeil.Money.payLeft _ _ _ q143 _ (HeckeWeil.Money.payRight _ _ _ q127 _ q346)
     have q353 := fun (q74 : q75 = q76 + q77) (q78 : q79 ≤ q75) (q80 : HeckeWeil.Money.scale 2 q81 = q82) (q83 : q84 < q85) (q86 : q84 = q87 + q88) (q89 : q82 = Real.log (HeckeWeil.Money.NormLemma.qp 0 9) + q90)
       (q91 : HeckeWeil.Money.scale 2 q87 = q90) (q92 : q85 = q93 + q81) (q94 : q95 ≤ q88) (q96 : g u ≤ q97) (q98 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q88) (q99 : HeckeWeil.Money.scale 9510 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q100 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q101 : Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (q102 : HeckeWeil.Money.scale 10000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q103 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q104 : Real.log 1 = 0) (q105 : Real.log
       (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q106 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q107 : q76 = -q108) (q109 : q79 = HeckeWeil.Money.scale 2 q93) => have q147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q146 (@HeckeWeil.Money.flipEq q79 _ q109) :); have q155 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q151 q154
       (HeckeWeil.Money.weakenEq _ _ q107) :); have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q165 q169 (@HeckeWeil.Money.flipEq _ _ q106) :); have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q168)
       (HeckeWeil.Money.payRight _ _ _ q163 _ q173) (@HeckeWeil.Money.flipEq _ _ q105) :); have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q180 (@HeckeWeil.Money.payZero 20480000 _) (HeckeWeil.Money.weakenEq _ _ q104) :);
       have q182 := (HeckeWeil.Money.stepLL _ _ _ q170 (HeckeWeil.Money.stepLL _ _ _ q174 q181) :); have q183 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q147 q155) q182 :); have q192 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q179 _ q185) q191 (@HeckeWeil.Money.weakenEq _ _ q101) :); have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q201 q204) q207 (@HeckeWeil.Money.flipEq _ _ q100) :);
       have q221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q198 _ q211) q220 (@HeckeWeil.Money.weakenEq q85 _ q92) :); have q222 := (HeckeWeil.Money.stepLL _ _ _ q192 (HeckeWeil.Money.stepLL _ _ _ q208 q221) :);
       have q235 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q226 q234 (@HeckeWeil.Money.flipEq _ q90 q91) :); have q243 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q218 _ q237) q242
       (@HeckeWeil.Money.weakenEq q82 _ q89) :); have q251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q247 q250 (@HeckeWeil.Money.flipEq q84 _ q86) :); have q252 := (HeckeWeil.Money.stepLL _ _ _ q235 (HeckeWeil.Money.stepLL _ _ _ q243 q251) :);
       have q253 := (HeckeWeil.Money.stepLL _ _ _ q183 (HeckeWeil.Money.stepLL _ _ _ q222 q252) :); have q259 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q257 q258 (@HeckeWeil.Money.weakenEq _ q82 q80) :);
       have q272 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q264 _ q262) q271 (@HeckeWeil.Money.weakenEq q75 _ q74) :); have q308 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q291 q296 q103)
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q302 q307 q102) :); have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q313 _ q321) q326 q98 :); have q333 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q330
       (HeckeWeil.Money.payRight _ _ _ q332 _ q331) q83 :); have q334 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q320 q99) (HeckeWeil.Money.stepLT _ _ _ q327 q333) :); have q352 := (fun (q110 : 0 < g u) =>
       have q283 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q264 _ q275) q282 (@HeckeWeil.Money.weakenEq q119 _ (@HeckeWeil.Money.DB.mulLogP _ q10 (@HeckeWeil.Money.stepTL _ _ q97 q110 q96))) :);
       have q309 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q259 q272) (HeckeWeil.Money.stepLT _ _ _ q283 q308) :); have q344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q332 _ q340)
       (HeckeWeil.Money.payRight _ _ _ q332 _ q343) (HeckeWeil.Money.DB.logPosLe _ _ q110 q96) :); have q348 := (HeckeWeil.Money.stepLL _ _ _ q344 (HeckeWeil.Money.payLe _ _ _ _ _ _ q345 q347 q94) :);
       have q349 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q336 q338 q78) q348 :); have q350 := (HeckeWeil.Money.stepTT _ _ _ q309 (HeckeWeil.Money.stepTL _ _ _ q334 q349) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ q253 q350) :) :); (HeckeWeil.Money.refuteLt _ _ q352 :)
     have q354 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 9 q2) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
     have q355 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q356 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q355
     have q357 := HeckeWeil.Money.NormLemma.tr _ _ _ q356 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q358 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q357
     have q359 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q358) (HeckeWeil.Money.NormLemma.rr q5)
     have q360 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q359 (y_big u))
     have q361 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.sqrtP _ (scale_pos c.q)) q360
     have q362 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 9 q2) (scale_pos c.q)
     have q363 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.relax _ _ (scale_pos c.q))
     have q365 := HeckeWeil.Money.NormLemma.rr (Nat.cast (steps u))
     have q366 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) q365
     have q367 := HeckeWeil.Money.Translate.yes _ _ q366 (And.left (steps_bounds u))
     have q368 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q367
     have q369 := HeckeWeil.Money.Translate.n_le _ _ _ _ q365 (HeckeWeil.Money.NormLemma.rr q5)
     have q370 := HeckeWeil.Money.Translate.yes _ _ q369 (And.right (steps_bounds u))
     have q371 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
     have q372 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q375 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ)
       (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ (HeckeWeil.Money.payLeaf 1 1 q10)
     have q376 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) q10 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale
       (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))))
     have q385 := fun (q377 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q378 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q380 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q377 :);
       have q381 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q378 :); have q384 := (fun (q379 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q382 := (HeckeWeil.Money.stepTL _ _ _ q381
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q379) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ q380 q382) :) :); (HeckeWeil.Money.refuteLe _ _ q384 :)
     have q386 := HeckeWeil.Money.protectCut _ q385 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q387 := Real.exp_pos (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q388 := HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q358) (@HeckeWeil.Money.NormLemma.rr _)) (Param.t_big u.base)
     have q389 := HeckeWeil.Money.DB.mulPP _ _ q386 (HeckeWeil.Money.stepTL _ _ _ q387 q388)
     have q392 := fun (q1 : ¬√(q2 * 0.1) * size x ≤ q5 * q6) => have q67 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q66 q1) :); have q68 := (HeckeWeil.Money.protectCut _ q46 (HeckeWeil.Money.stepLT _ _ _ q48 q67)
       (Real.sqrt_nonneg q39) :); have q73 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 2 q68) (HeckeWeil.Money.weakenEq _ _ q72) :); have q364 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q48 q67) :);
       have q373 := (HeckeWeil.Money.protectCut _ q353 (HeckeWeil.Money.DB.mulLogP _ _ q73) (@HeckeWeil.Money.DB.logPosLe _ q31 (HeckeWeil.Money.DB.evenPos _ 2 q68) (HeckeWeil.Money.weakenEq _ _ q72)) (HeckeWeil.Money.DB.sqrtLog _ q354)
       (HeckeWeil.Money.DB.logPosLt _ _ q361 q67) (HeckeWeil.Money.DB.mulLogP _ _ q361) (HeckeWeil.Money.DB.mulLogP _ _ q362) q363 q364 (HeckeWeil.Money.DB.logPosLe _ _ q368 q370) (HeckeWeil.Money.weakenEq _ q97 (g_eq u))
       (@HeckeWeil.Money.DB.logPosLe _ q5 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q359 (y_big u))) q371 (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl)
       (HeckeWeil.Money.LogConst.ratLog 0 9) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q372 (Real.log_inv q10) (HeckeWeil.Money.DB.powLog q38 2) :);
       have q374 := (HeckeWeil.Money.protectCut _ q29 (HeckeWeil.Money.protectCut _ q36 q73 q373) :); have q390 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q375 q376 q374)
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q376 q13 q389) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q23 q390) :)
     exact Classical.byContradiction q392)
  have err : pair R (c.showFlag x) -
      pair (c.baseFlag N Z) (c.showFlag x) ≤ (scale c.q / u.Y) * 0.01 := by
    refine (le_abs_self _).trans ((abs_pair_sub_left ..).trans ?_)
    unfold R
    rw [baseFlag, c.P.dist_route]
    refine (mul_le_mul h.close_work sz (size_nonneg _) (by (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 qi2 _ _
                                                            let q2 := √(scale c.q)
                                                            let q3 := Real.log (Nat.cast (Param.r u.base))
                                                            let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                            let q5 := HeckeWeil.Money.scale 1 q4
                                                            let q6 : ℝ := Nat.cast u.base.t
                                                            let q7 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))
                                                            let q8 := HeckeWeil.Money.scale 0 q3 + q5 + q7
                                                            have q9 := HeckeWeil.Money.payScale 1 100 q8 (HeckeWeil.Money.scale 100 q3 + q5 + q7) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _
                                                              (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                            have q10 := HeckeWeil.Money.payScale 1 1 q8 (HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4 + q7) q4 (@HeckeWeil.Money.payLeft 1 _ _ q7 q4
                                                              (@HeckeWeil.Money.payRight 1 q5 _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                                                            have q11 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                            have q12 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q6 _ (@HeckeWeil.Money.NormLemma.ticomm q6 _) (@HeckeWeil.Money.relax _ _
                                                              (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                                                            have q13 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)
                                                            have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6)) :) _ q13
                                                            have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4) _ q14
                                                            have q16 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6) :)
                                                            have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)) _ q16
                                                            have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4) _ q17
                                                            have q19 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q10 q11) (HeckeWeil.Money.payLe _ _ _ _ _ _ q15 q18 q12)
                                                            have q20 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                            have q21 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                            have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                              (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q6)))
                                                            have q23 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q21 q22) (Param.r_eq u.base)
                                                            have q24 := HeckeWeil.Money.DB.logPosLe _ _ q20 (HeckeWeil.Money.flipEq _ _ q23)
                                                            have q25 := HeckeWeil.Money.payLe _ _ _ _ _ _ q18 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 100 q3))) q24
                                                            let q27 := q4 ^ HeckeWeil.Money.NormLemma.qp 0 24
                                                            have q31 := fun (q26 : q27 < 0) => have q30 := (fun (q28 : 0 ≤ q4) => have q29 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 24) q28 :);
                                                              (HeckeWeil.Money.absurdLe _ _ q29 q26 :) :); (HeckeWeil.Money.refuteLe _ _ q30 :)
                                                            let q33 := q27⁻¹
                                                            have q37 := fun (q32 : q33 < 0) => have q36 := (fun (q34 : 0 ≤ q27) => have q35 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q27) q34 :);
                                                              (HeckeWeil.Money.absurdLe _ _ q35 q32 :) :); (HeckeWeil.Money.refuteLe _ _ q36 :)
                                                            have q43 := fun (q38 : q33 * q2 < 0) (q39 : 0 ≤ q2) => have q42 := (fun (q40 : 0 ≤ q33) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q40 q39) q38 :);
                                                              (HeckeWeil.Money.refuteLe _ _ q42 :)
                                                            have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                            have q45 := HeckeWeil.Money.Translate.rdiv (Nat.cast 4) ((10 ^ 2 : ℝ) :)
                                                            have q46 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                            have q47 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
                                                            have q48 := HeckeWeil.Money.NormLemma.tr _ _ _ q47 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
                                                            have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q46 q48)
                                                            have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q49) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
                                                            have q51 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q50
                                                            have q52 := HeckeWeil.Money.NormLemma.qp_mul 3 0 0 99 0 24 rfl
                                                            have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ q45 (HeckeWeil.Money.NormLemma.tr _ _ _ q51 q52)
                                                            have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 4 2) q53
                                                            have q55 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                                              (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q54
                                                            have q56 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q55)
                                                            have q57 := HeckeWeil.Money.NormLemma.tr _ _ _ q56 (HeckeWeil.Money.NormLemma.ticomm q2 q33)
                                                            have q58 := HeckeWeil.Money.Translate.rdiv q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)
                                                            have q59 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q3 * 100) 0.04))) _ q58 q57
                                                            have q60 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q59
                                                            have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q3) _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                            have q65 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6) + HeckeWeil.Money.scale 100 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6)) :) _ q64
                                                            have q66 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q3 + q5 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6) + HeckeWeil.Money.scale 100
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))) :)
                                                            have q75 := fun (q67 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q68 : HeckeWeil.Money.scale 10000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q70 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                              (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                              (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q67 :); have q71 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                              (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                              (@HeckeWeil.Money.payLeaf 0 48045692 _))) q68 :); have q74 := (fun (q69 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q72 := (HeckeWeil.Money.stepTL _ _ _ q71
                                                              (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q69) :);
                                                              (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q70 q72) :) :); (HeckeWeil.Money.refuteLe _ _ q74 :)
                                                            have q76 := HeckeWeil.Money.protectCut _ q75 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                            have q77 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                              (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                              (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                            have q78 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q77
                                                            have q79 := HeckeWeil.Money.NormLemma.tr _ _ _ q78 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                            have q80 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q79
                                                            have q81 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q80) (HeckeWeil.Money.NormLemma.rr q6)
                                                            have q82 := HeckeWeil.Money.Translate.yes _ _ q81 (Param.t_big u.base)
                                                            have q83 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q82
                                                            have q84 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q3 + q5 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6) + HeckeWeil.Money.scale 100
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))) :)
                                                            have q85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q3 + q5) _ q14
                                                            have q86 := HeckeWeil.Money.payLt _ _ _ _ _ _ q84 q85 (HeckeWeil.Money.DB.mulPP _ _ q76 q83)
                                                            have q89 := fun (q1 : @Not (@LE.le ℝ _ 0 (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)))) => have q61 := (HeckeWeil.Money.refuteLe _ _
                                                              (HeckeWeil.Money.Translate.no _ _ q60 q1) :); have q62 := (HeckeWeil.Money.protectCut _ q43 q61 (Real.sqrt_nonneg (scale c.q)) :); have q63 := (HeckeWeil.Money.protectCut _ q31
                                                              (HeckeWeil.Money.protectCut _ q37 q62) :); have q87 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q65 q66 q63) q86 :);
                                                              have q88 := (HeckeWeil.Money.stepLT _ _ _ q19 (HeckeWeil.Money.stepLT _ _ _ q25 q87) :); (HeckeWeil.Money.crash _ q88 :)
                                                            exact Classical.byContradiction q89))).trans ?_
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _
     let q2 := scale c.q
     let q3 := √q2
     let q4 : ℝ := Nat.cast u.Y
     let q5 := Real.log (Nat.cast (Param.r u.base))
     have q6 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have q16 := fun (q7 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q8 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q7 :); have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30715692 _))) q8 :); have q15 := (fun (q9 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q13 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q12 q9 :); have q14 := (HeckeWeil.Money.stepTT _ _ _ q10 (HeckeWeil.Money.stepTT _ _ _ q11 q13) :);
       (HeckeWeil.Money.crash _ q14 :) :); (HeckeWeil.Money.refuteLt _ _ q15 :)
     have q17 := HeckeWeil.Money.protectCut _ q16 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q18 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q6 2) HeckeWeil.Money.DB.onePos q17
     have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q20
     have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ q21 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q22
     let q24 : ℝ := Nat.cast u.base.t
     have q25 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23) (HeckeWeil.Money.NormLemma.rr q24)
     have q26 := HeckeWeil.Money.Translate.yes _ _ q25 (Param.t_big u.base)
     have q27 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q26
     let q29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q24)
     let q30 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q24
     have q33 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q29) _ (HeckeWeil.Money.payLeaf 0 1 q30)
     have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q33
     have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q30) _ (HeckeWeil.Money.payLeaf 1 1 q29)
     have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q35
     have q41 := fun (q28 : q29 = q30) (q31 : q29 ≤ q5) => have q37 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q36 (HeckeWeil.Money.flipEq _ _ q28) :); have q40 := (fun (q32 : q5 < q30) => have q38 := (HeckeWeil.Money.stepLT _ _ _
       (@HeckeWeil.Money.payLe 1 _ _ _ q29 q5 q36 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q31) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q30 (@HeckeWeil.Money.payLeft 1 _ _ _ q5
       (@HeckeWeil.Money.payLeaf 1 1 q5)) q34 q32) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q37 q38) :) :); (HeckeWeil.Money.refuteLt _ _ q40 :)
     have q42 := HeckeWeil.Money.NormLemma.ticomm q24 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q43 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q44 := HeckeWeil.Money.DB.rpPos _ q24 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q45 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q24 q24
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q24)))
     have q47 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q45 q46) (Param.r_eq u.base)
     have q48 := HeckeWeil.Money.DB.logPosLe _ _ q44 (HeckeWeil.Money.flipEq _ _ q47)
     have q49 := HeckeWeil.Money.protectCut _ q41 (HeckeWeil.Money.DB.rpLog _ _ _ q42 q43) q48
     have q50 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q18 q27) q49
     let q52 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
     have q56 := fun (q51 : q52 ≤ 0) => have q55 := (fun (q53 : 0 < q5) => have q54 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q53 :); (HeckeWeil.Money.absurdLt _ _ q54 q51 :) :);
       (HeckeWeil.Money.refuteLt _ _ q55 :)
     let q58 := HeckeWeil.Money.scale 1 q52
     let q59 := HeckeWeil.Money.scale 100 q5
     let q63 := q52 ^ HeckeWeil.Money.NormLemma.qp 0 24
     let q65 := q63⁻¹
     let q66 := q3 * q3
     let q67 := q65 * q66
     let q68 := Real.log q67
     let q69 := Real.log q65
     let q70 := Real.log q66
     let q72 := q4 * q67
     let q73 := Real.log q72
     let q74 := Real.log q4
     let q76 := q4⁻¹ * q2
     let q77 := Real.log (HeckeWeil.Money.NormLemma.qp 0 99 * q76)
     let q79 := Real.log q76
     let q81 := Real.log q4⁻¹
     let q82 := Real.log q2
     let q84 := Real.log q3
     let q89 := Real.log (q24 ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
     let q91 := Real.log q24
     let q103 := Real.log q63
     have q108 := HeckeWeil.Money.payLeaf 256000000000000 64000000 q74
     let q109 := HeckeWeil.Money.scale 64000000 q81
     have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 66560000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q109 _ q108)
     have q111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q110
     let q112 := HeckeWeil.Money.scale 64000000 q79
     let q113 := HeckeWeil.Money.scale 64000000 q77
     let q114 := q112 + (HeckeWeil.Money.scale 64000000 q82 + q113)
     let q115 := HeckeWeil.Money.scale 2560000 (Real.log q5)
     let q116 := HeckeWeil.Money.scale 64000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99)) + q115
     let q117 := Real.log q52
     let q118 := HeckeWeil.Money.scale 2560000 q117
     let q119 := q118 + HeckeWeil.Money.scale 64000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q120 := q114 + (q116 + q119)
     let q121 := HeckeWeil.Money.scale 128000000 q84
     let q122 := HeckeWeil.Money.scale 64000000 q69 + q121
     let q123 := HeckeWeil.Money.scale 64000000 q103 + q122
     let q124 := HeckeWeil.Money.scale 64000000 q70
     let q125 := HeckeWeil.Money.scale 64000000 q68
     let q126 := q125 + HeckeWeil.Money.scale 64000000 q73
     let q127 := q124 + q126
     let q128 := q123 + q127
     let q129 := Real.log q30
     let q130 := HeckeWeil.Money.scale 2560000 q129
     let q131 := q130 + HeckeWeil.Money.scale 2560000 q91
     let q132 := HeckeWeil.Money.scale 2560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q131
     let q133 := HeckeWeil.Money.scale 256000000000000 q89
     let q134 := q133 + HeckeWeil.Money.scale 255999872000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q135 := q132 + (q134 + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q136 := q128 + q135
     have q137 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q111)
     have q138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 256000064000000 q74) _ (HeckeWeil.Money.payLeaf 64000000 64000000 q81)
     have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 66560000 (Real.log 1)) _ q138
     have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q139
     have q141 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q140)
     have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64000000 q103) _ (@HeckeWeil.Money.payLeft 64000000 _ _ q121 q69 (@HeckeWeil.Money.payLeaf 0 64000000 q69))
     have q144 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q143)
     let q145 := HeckeWeil.Money.scale 128000000 q81 + HeckeWeil.Money.scale 256000064000000 q74
     let q146 := HeckeWeil.Money.scale 66560000 (Real.log 1) + q145
     let q147 := HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q146 + q120
     let q148 := HeckeWeil.Money.scale 0 q69
     have q149 := HeckeWeil.Money.payLeft _ _ _ (q148 + q121) _ (HeckeWeil.Money.payLeaf 0 64000000 q103)
     have q150 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q149)
     have q151 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q147 _ q150)
     have q153 := HeckeWeil.Money.payLeaf 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 2559998720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q153
     have q155 := HeckeWeil.Money.payLeft _ _ _ q120 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q154)
     let q156 := HeckeWeil.Money.scale 0 q103
     let q157 := q156 + (q148 + q121)
     let q158 := q157 + q127
     let q159 := q158 + q135
     let q160 := HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q146 + q120
     let q161 := q160 + q159
     have q162 := HeckeWeil.Money.payScale 255999872000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q161 (q147 + q159) 1 (HeckeWeil.Money.payLeft _ _ _ q159 _ q155)
     have q163 := HeckeWeil.Money.payLeaf 255999872000000 255999872000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q164 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q163
     have q165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1) _ q164
     have q166 := HeckeWeil.Money.payLeft _ _ _ q120 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q165)
     have q167 := HeckeWeil.Money.payScale 255999872000000 1 q161
       (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 511999744000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q146 + q120 + q159) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ q159 _ q166)
     have q170 := HeckeWeil.Money.payLeaf 255999872000000 255999872000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
       (HeckeWeil.Money.payRight _ _ _ q133 _ q170)
     have q172 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q171)
     have q174 := HeckeWeil.Money.payLeaf 66560000 5120000 (Real.log 1)
     have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q174)
     let q176 := q133 + HeckeWeil.Money.scale 511999744000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q177 := q158 + (q132 + (q176 + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q178 := HeckeWeil.Money.payLeft _ _ _ q177 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q175)
     have q180 := HeckeWeil.Money.payLeaf 7680000 64000000 (Real.log 1)
     have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q180)
     have q182 := HeckeWeil.Money.payLeft _ _ _ (q114 + (q116 + (q118 + HeckeWeil.Money.scale 128000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))) _ q181
     have q183 := HeckeWeil.Money.payRight _ _ _ q114 _ (@HeckeWeil.Money.payRight 64000000 q119 _ q116 _ (@HeckeWeil.Money.payRight 64000000 _ _ q118 _ (@HeckeWeil.Money.payLeaf 64000000 64000000 _)))
     have q184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 71680000 (Real.log 1) + q145)) _ q183
     have q185 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q177 _ q184)
     have q186 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q177 _ q182) q185
     have q187 := HeckeWeil.Money.payLeaf 64000000 64000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99))
     have q188 := HeckeWeil.Money.payLeft _ _ _ (q118 + HeckeWeil.Money.scale 128000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q187)
     let q189 := HeckeWeil.Money.scale 7680000 (Real.log 1) + q145
     let q190 := HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q189
     have q191 := HeckeWeil.Money.payRight _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q188)
     have q194 := HeckeWeil.Money.payLeaf 66560000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 128000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99)) + q115) _ (HeckeWeil.Money.payRight _ _ _ q118 _ q194)
     have q196 := HeckeWeil.Money.payRight _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q195)
     have q197 := HeckeWeil.Money.payLeaf 61440000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q197
     have q199 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q198)
     let q200 := q118 + HeckeWeil.Money.scale 66560000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q201 := HeckeWeil.Money.scale 128000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99)) + q115 + q200
     let q202 := q114 + q201
     let q203 := q190 + q202
     have q204 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q199)
     let q205 := q158 + (q132 + (q176 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q206 := q203 + q205
     have q207 := HeckeWeil.Money.payScale 61440000 1 (q203 + q177) q206 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q204
     have q208 := HeckeWeil.Money.payLeaf 61440000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q208
     have q210 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q209)
     have q211 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q210)
     have q213 := HeckeWeil.Money.payLeaf 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 255999872000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q213
     have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1) _ q214
     have q216 := HeckeWeil.Money.payLeft _ _ _ q202 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q215)
     have q217 := HeckeWeil.Money.payScale 61440000 2 q206
       (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q189 + q202 + q205) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q205 _ q216)
     have q218 := HeckeWeil.Money.payLeaf 7680000 61440000 (Real.log 1)
     have q219 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q218)
     have q220 := HeckeWeil.Money.payLeft _ _ _ q205 _ (HeckeWeil.Money.payLeft _ _ _ q202 _ q219)
     have q222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 511999744000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 256000000000000 q89)
     have q223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q222
     have q224 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q132 _ q223)
     let q225 := HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 69120000 (Real.log 1) + q145)
     let q226 := q225 + q202
     let q227 := HeckeWeil.Money.scale 0 q89
     let q228 := q227 + HeckeWeil.Money.scale 511999744000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q229 := q226 + (q158 + (q132 + q228))
     have q230 := HeckeWeil.Money.payScale 2560000 100000000 q229 (q226 + q205) q89 (HeckeWeil.Money.payRight _ _ _ q226 _ q224)
     have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 2560000 _ _ q130 q91 (@HeckeWeil.Money.payLeaf 2560000 2560000 q91))
     have q232 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q231)
     let q233 := HeckeWeil.Money.scale 2560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q130 + HeckeWeil.Money.scale 5120000 q91) + q228
     let q234 := q226 + (q158 + q233)
     have q235 := HeckeWeil.Money.payScale 2560000 1 q229 q234 q91 (HeckeWeil.Money.payRight _ _ _ q226 _ q232)
     have q238 := HeckeWeil.Money.payLeft _ _ _ q127 _ (@HeckeWeil.Money.payRight 128000000 _ _ q156 q84 (@HeckeWeil.Money.payRight 128000000 _ q121 q148 q84 (@HeckeWeil.Money.payLeaf 0 128000000 q84)))
     have q239 := HeckeWeil.Money.payRight _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q238)
     let q240 := q156 + (q148 + HeckeWeil.Money.scale 0 q84) + q127 + q233
     have q241 := HeckeWeil.Money.payScale 64000000 2 (q226 + q240) q234 q84 q239
     have q242 := HeckeWeil.Money.payLeft _ _ _ q201 _ (@HeckeWeil.Money.payRight 64000000 _ _ q112 q82 (@HeckeWeil.Money.payLeft 64000000 _ _ q113 q82 (@HeckeWeil.Money.payLeaf 64000000 64000000 q82)))
     have q243 := HeckeWeil.Money.payLeft _ _ _ q240 _ (HeckeWeil.Money.payRight _ _ _ q225 _ q242)
     have q245 := HeckeWeil.Money.payRight _ _ _ (q156 + (q148 + HeckeWeil.Money.scale 0 q84)) _ (@HeckeWeil.Money.payLeft 64000000 _ q124 q126 q70 (@HeckeWeil.Money.payLeaf 0 64000000 q70))
     let q246 := q225 + (q112 + (HeckeWeil.Money.scale 128000000 q82 + q113) + q201)
     have q247 := HeckeWeil.Money.payRight _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q245)
     let q248 := HeckeWeil.Money.scale 0 q70
     let q249 := q248 + q126
     have q250 := HeckeWeil.Money.payLeft _ _ _ q249 _ (@HeckeWeil.Money.payRight 64000000 _ _ q156 q84 (@HeckeWeil.Money.payRight 64000000 _ _ q148 q84 (@HeckeWeil.Money.payLeaf 0 64000000 q84)))
     have q251 := HeckeWeil.Money.payRight _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q250)
     have q252 := HeckeWeil.Money.payLeft _ _ _ q249 _ (@HeckeWeil.Money.payRight 64000000 _ _ q156 q84 (@HeckeWeil.Money.payRight 64000000 _ q121 q148 q84 (@HeckeWeil.Money.payLeaf 64000000 64000000 q84)))
     have q253 := HeckeWeil.Money.payRight _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q252)
     let q255 := q157 + q249 + q233
     have q256 := HeckeWeil.Money.payLeft _ _ _ q255 _ (@HeckeWeil.Money.payLeft 64000000 _ q225 q202 q81 (@HeckeWeil.Money.payRight 64000000 _ _ _ q81 (@HeckeWeil.Money.payRight 64000000 _ q145 _ q81 q138)))
     have q257 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payRight _ _ _ q225 _ q242)
     let q258 := HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 69120000 (Real.log 1) + (q109 + HeckeWeil.Money.scale 256000064000000 q74))
     have q259 := HeckeWeil.Money.payRight _ _ _ q258 _ (@HeckeWeil.Money.payLeft 64000000 q114 _ q201 q79 (@HeckeWeil.Money.payLeft 64000000 q112 _ _ q79 (@HeckeWeil.Money.payLeaf 64000000 64000000 q79)))
     have q261 := HeckeWeil.Money.payLeft _ _ _ q255 _ (@HeckeWeil.Money.payRight 64000000 _ q202 q258 _ (@HeckeWeil.Money.payRight 64000000 _ q201 q114 _ (@HeckeWeil.Money.payLeft 64000000 q116 _ q200 _
       (HeckeWeil.Money.payLeft _ _ _ q115 _ q187))))
     have q262 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q261 (HeckeWeil.Money.payLeft _ _ _ q255 _ q259)
     let q263 := q116 + q200
     have q264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64000000 q82) _ (HeckeWeil.Money.payLeaf 64000000 64000000 q77)
     have q265 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q264)
     have q266 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payRight _ _ _ q258 _ q265)
     have q270 := HeckeWeil.Money.payRight _ _ _ q157 _ (@HeckeWeil.Money.payRight 64000000 _ q126 q248 q73 (@HeckeWeil.Money.payRight 64000000 _ _ q125 q73 (@HeckeWeil.Money.payLeaf 0 64000000 q73)))
     let q271 := q112 + (HeckeWeil.Money.scale 64000000 q82 + HeckeWeil.Money.scale 128000000 q77)
     let q272 := q271 + q263
     have q273 := HeckeWeil.Money.payRight _ _ _ (q258 + q272) _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q270)
     have q274 := HeckeWeil.Money.payLeaf 256000064000000 64000000 q74
     have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69120000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q109 _ q274)
     have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q275
     let q277 := q125 + HeckeWeil.Money.scale 0 q73
     let q278 := q248 + q277
     have q279 := HeckeWeil.Money.payLeft _ _ _ (q157 + q278 + q233) _ (HeckeWeil.Money.payLeft _ _ _ q272 _ q276)
     have q280 := HeckeWeil.Money.payRight _ _ _ q157 _ (@HeckeWeil.Money.payRight 64000000 q277 _ q248 q68 (@HeckeWeil.Money.payLeft 64000000 q125 _ _ q68 (@HeckeWeil.Money.payLeaf 64000000 64000000 q68)))
     let q281 := HeckeWeil.Money.scale 69120000 (Real.log 1) + (q109 + HeckeWeil.Money.scale 256000128000000 q74)
     let q282 := HeckeWeil.Money.scale 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q281
     let q283 := q282 + q272
     have q284 := HeckeWeil.Money.payRight _ _ _ q283 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q280)
     have q286 := HeckeWeil.Money.payLeft _ _ _ q278 _ (@HeckeWeil.Money.payRight 64000000 _ q122 q156 q69 (@HeckeWeil.Money.payLeft 64000000 q148 _ q121 q69 (@HeckeWeil.Money.payLeaf 0 64000000 q69)))
     have q287 := HeckeWeil.Money.payRight _ _ _ q283 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q286)
     have q288 := HeckeWeil.Money.payLeft _ _ _ q277 _ (HeckeWeil.Money.payLeaf 0 64000000 q70)
     have q289 := HeckeWeil.Money.payRight _ _ _ (q156 + q122) _ q288
     have q290 := HeckeWeil.Money.payRight _ _ _ q283 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q289)
     have q292 := HeckeWeil.Money.payRight _ _ _ q271 _ (@HeckeWeil.Money.payRight 2560000 _ q200 q116 q117 (@HeckeWeil.Money.payLeft 2560000 _ q118 _ q117 (@HeckeWeil.Money.payLeaf 0 2560000 q117)))
     let q293 := q124 + q277
     let q294 := q156 + q122 + q293 + q233
     have q295 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payRight _ _ _ q282 _ q292)
     let q296 := q282 + (q271 + (q116 + (HeckeWeil.Money.scale 0 q117 + HeckeWeil.Money.scale 66560000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))))
     let q297 := q296 + q294
     have q298 := HeckeWeil.Money.payScale 2560000 1 q297 (q283 + q294) q117 q295
     have q299 := HeckeWeil.Money.payRight _ _ _ q296 _ (@HeckeWeil.Money.payLeft 64000000 _ _ q233 q103 (@HeckeWeil.Money.payLeft 64000000 _ q123 q293 q103 (@HeckeWeil.Money.payLeft 64000000 q156 _ q122 q103
       (HeckeWeil.Money.payLeaf 0 64000000 q103))))
     let q300 := q123 + q293
     let q301 := q300 + q233
     have q302 := HeckeWeil.Money.payScale 2560000 25 q297 (q296 + q301) q103 q299
     have q305 := HeckeWeil.Money.payLeaf 64000000 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q117) _ q305
     have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99)) + HeckeWeil.Money.scale 0 (Real.log q5)) _ q306
     have q308 := HeckeWeil.Money.payRight _ _ _ q282 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q307)
     have q309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99))) _ (HeckeWeil.Money.payLeaf 0 2560000 (Real.log q5))
     have q310 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q117 + HeckeWeil.Money.scale 66560000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q309
     have q311 := HeckeWeil.Money.payRight _ _ _ q282 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q310)
     have q312 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q308) (HeckeWeil.Money.payLeft _ _ _ q301 _ q311)
     have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 64000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 2560000 q117)
     have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99)) + HeckeWeil.Money.scale 0 (Real.log q5)) _ q313
     have q315 := HeckeWeil.Money.payRight _ _ _ q282 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q314)
     have q322 := fun (q316 : 0 < q63) (q317 : 0 < HeckeWeil.Money.NormLemma.qp 0 24) (q318 : 0 ≤ q52) => have q321 := (fun (q319 : q52 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.rpZeroPos _ _ q317 q318 q319) q316 :);
       (HeckeWeil.Money.refuteLe _ _ q321 :)
     have q325 := HeckeWeil.Money.payRight _ _ _ q300 _ (@HeckeWeil.Money.payLeft 2560000 _ q132 q228 _ (@HeckeWeil.Money.payLeft 2560000 _ _ q131 _ (@HeckeWeil.Money.payLeaf 0 2560000 _)))
     let q326 := HeckeWeil.Money.scale 64000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99)) + HeckeWeil.Money.scale 0 (Real.log q5) + q119
     let q327 := q271 + q326
     let q328 := q282 + q327
     have q329 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q328 _ q325) (@HeckeWeil.Money.payRight 2560000 _ q301 q328 q91 (@HeckeWeil.Money.payRight 2560000 _ q233 q300 q91
       (HeckeWeil.Money.payLeft _ _ _ q228 _ q231)))
     have q330 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 q91) _ (HeckeWeil.Money.payLeaf 2560000 2560000 q129)
     have q331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q330
     have q332 := HeckeWeil.Money.payRight _ _ _ q300 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q331)
     have q336 := HeckeWeil.Money.payLeaf 0 17743351128319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1
     have q337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q336
     have q338 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q337)
     let q339 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 5120000 q129 + HeckeWeil.Money.scale 2560000 q91)
     let q340 := q300 + (q339 + q228)
     let q341 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q281 + q327 + q340
     have q342 := HeckeWeil.Money.payScale 2559998719999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999713479644 6931 q341 (q328 + q340) 1 (HeckeWeil.Money.payLeft _ _ _ q340 _ q338)
     have q343 := HeckeWeil.Money.payLeaf 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135332650000 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134796440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 255999872000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q343
     have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q344
     have q346 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q345)
     let q347 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 51199974399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994270129090000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q281 + q327 + q340
     have q348 := HeckeWeil.Money.payScale 2559998719999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999713479644 10000 q341 q347 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q340 _ q346)
     have q351 := HeckeWeil.Money.payLeaf 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 255999872000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q351
     have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q352
     have q354 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q353)
     let q355 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q281 + q327 + q340
     have q356 := HeckeWeil.Money.payScale 2559998719999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999713520977 10000 q355 q347 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q340 _ q354)
     have q357 := HeckeWeil.Money.payLeaf 0 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1
     have q358 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q357
     have q359 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q358)
     let q360 := HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q281 + q327
     have q361 := HeckeWeil.Money.payScale 2559998719999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999713520977 6932 q355 (q360 + q340) 1 (HeckeWeil.Money.payLeft _ _ _ q340 _ q359)
     have q362 := HeckeWeil.Money.payRight _ _ _ q300 _ (@HeckeWeil.Money.payRight 255999872000000 _ q228 q339 _ (@HeckeWeil.Money.payLeft 255999872000000 _ _ _ _ (@HeckeWeil.Money.payRight 255999872000000 _ _ q227 _ q170)))
     have q363 := HeckeWeil.Money.payLeaf 256000128000000 255999872000000 q74
     have q364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69120000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q109 _ q363)
     have q365 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q364
     let q366 := q300 + (q339 + (q227 + HeckeWeil.Money.scale 255999872000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q367 := HeckeWeil.Money.payLeft _ _ _ q366 _ (HeckeWeil.Money.payLeft _ _ _ q327 _ q365)
     have q369 := HeckeWeil.Money.payLeaf 256000000000000 256000000000000 q74
     have q370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69120000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q109 _ q369)
     have q371 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q370
     have q372 := HeckeWeil.Money.payLeft _ _ _ q366 _ (HeckeWeil.Money.payLeft _ _ _ q327 _ q371)
     have q373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 255999872000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 256000000000000 q89)
     have q374 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q373
     have q375 := HeckeWeil.Money.payRight _ _ _ q300 _ (HeckeWeil.Money.payRight _ _ _ q339 _ q374)
     let q376 := q109 + HeckeWeil.Money.scale 256000000000000 q74
     let q377 := HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 69120000 (Real.log 1) + q376)
     have q378 := HeckeWeil.Money.payRight _ _ _ (q377 + q327) _ q375
     have q381 := HeckeWeil.Money.payRight _ _ _ q124 _ (@HeckeWeil.Money.payRight 64000000 _ _ q125 q73 (@HeckeWeil.Money.payLeaf 0 64000000 q73))
     let q382 := q134 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q383 := q339 + q382
     have q384 := HeckeWeil.Money.payLeft _ _ _ q383 _ (HeckeWeil.Money.payRight _ _ _ q123 _ q381)
     let q385 := q377 + (q114 + q326)
     let q387 := q128 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q131 + q382)
     have q388 := HeckeWeil.Money.payLeft _ _ _ q387 _ (@HeckeWeil.Money.payRight 2560000 _ q120 q377 _ (@HeckeWeil.Money.payRight 2560000 q326 _ q114 _ (@HeckeWeil.Money.payLeft 2560000 _ q116 q119 _ q309)))
     have q390 := HeckeWeil.Money.payLeaf 66560000 2560000 (Real.log 1)
     have q391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q376 _ q390)
     have q392 := HeckeWeil.Money.payLeft _ _ _ q387 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q391)
     let q393 := HeckeWeil.Money.scale 66560000 (Real.log 1) + q376
     have q394 := HeckeWeil.Money.payLeaf 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000 5120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 255999872000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q394
     have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1) _ q395
     have q397 := HeckeWeil.Money.payLeft _ _ _ q120 _ (HeckeWeil.Money.payLeft _ _ _ q393 _ q396)
     let q398 := HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134924440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q393 + q120
     have q399 := HeckeWeil.Money.payScale 2560000 2 (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134919320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q393 + q120 + q387) (q398 + q387) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q387 _ q397)
     have q400 := HeckeWeil.Money.payRight _ _ _ q128 _ (@HeckeWeil.Money.payLeft 2560000 _ q132 q382 _ (@HeckeWeil.Money.payLeft 2560000 _ _ q131 _ (@HeckeWeil.Money.payLeaf 0 2560000 _)))
     have q401 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q399 (HeckeWeil.Money.payRight _ _ _ q398 _ q400)
     have q402 := HeckeWeil.Money.payRight _ _ _ q398 _ (@HeckeWeil.Money.payRight 61440000 q135 _ q128 _ (@HeckeWeil.Money.payRight 61440000 _ q382 q132 _ (@HeckeWeil.Money.payRight 61440000 _ _ q134 _ q198)))
     let q403 := q398 + q136
     have q404 := HeckeWeil.Money.payScale 15000 4096 q403 (q398 + (q128 + (q132 + q382))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q402
     have q405 := HeckeWeil.Money.payLeaf 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997134924440000 285330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 255999872000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q405
     have q407 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1) _ q406
     have q408 := HeckeWeil.Money.payLeft _ _ _ q120 _ (HeckeWeil.Money.payLeft _ _ _ q393 _ q407)
     have q409 := HeckeWeil.Money.payScale 15000 19022 q403
       (HeckeWeil.Money.scale 17745911127039999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998014127412564 1 + (HeckeWeil.Money.scale 255999872000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25599987199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997135209770000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q393 + q120 + q136) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q136 _ q408)
     have q415 := fun (q57 : q58 = q59 → q29 = q30 → 0 < q52 → q5 ≤ q29 → 0 < q30) (q60 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (q61 : q30 ≤ q5) (q62 : 0 < q63) (q64 : q68 = q69 + q70) (q71 : q73 = q74 + q68) (q75 : q77 < q73) (q78 : q77 = Real.log (HeckeWeil.Money.NormLemma.qp 0 99) + q79) (q80 : q79 = q81 + q82) (q83 : q70 = q84 + q84) (q85 : q5 ≤ q29)
       (q86 : HeckeWeil.Money.scale 2 q84 = q82) (q87 : q29 = q30) (q88 : q74 ≤ q89) (q90 : HeckeWeil.Money.scale 100000000 q89 = HeckeWeil.Money.scale 1 q91) (q92 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q74) (q93 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q94 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q95 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (q96 : Real.log (HeckeWeil.Money.NormLemma.qp 0 99) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) (q97 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (q98 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q99 : Real.log 1 = 0) (q100 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q101 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q102 : q69 = -q103) (q104 : 0 < HeckeWeil.Money.NormLemma.qp 0 24) (q105 : q58 = q59) (q106 : q81 = -q74) => have q142 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q137) q141
       (HeckeWeil.Money.flipEq _ _ q106) :); have q152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q147 _ q144) q151 (@HeckeWeil.Money.weakenEq q69 _ q102) :);
       have q168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q162 q167 (@HeckeWeil.Money.flipEq _ _ q101) :); have q169 := (HeckeWeil.Money.stepLL _ _ _ q142 (HeckeWeil.Money.stepLL _ _ _ q152 q168) :);
       have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q166) (HeckeWeil.Money.payRight _ _ _ q160 _ q172) (@HeckeWeil.Money.flipEq _ _ q100) :); have q179 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 5120000 _) q178 (HeckeWeil.Money.flipEq _ _ q99) :); have q192 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q186 (HeckeWeil.Money.payLeft _ _ _ q177 _ q191) (@HeckeWeil.Money.flipEq _ _ q96) :);
       have q193 := (HeckeWeil.Money.stepLL _ _ _ q173 (HeckeWeil.Money.stepLL _ _ _ q179 q192) :); have q212 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q177 _ q196) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q207 q211)
       (@HeckeWeil.Money.weakenEq _ _ q95) :); have q221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q211 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q217 q220) (@HeckeWeil.Money.weakenEq _ _ q94) :);
       have q236 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q230 q235 (@HeckeWeil.Money.weakenEq _ _ q90) :); have q237 := (HeckeWeil.Money.stepLL _ _ _ q212 (HeckeWeil.Money.stepLL _ _ _ q221 q236) :);
       have q244 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q241 q243 (@HeckeWeil.Money.weakenEq _ q82 q86) :); have q254 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q247 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 q253)
       (@HeckeWeil.Money.weakenEq q70 _ q83) :); have q260 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q256 q257) (HeckeWeil.Money.payLeft _ _ _ q255 _ q259) (@HeckeWeil.Money.flipEq q79 _ q80) :);
       have q267 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q262 q266 (@HeckeWeil.Money.flipEq q77 _ q78) :); have q268 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q244 q254) (HeckeWeil.Money.stepLL _ _ _ q260 q267) :);
       have q269 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q169 q193) (HeckeWeil.Money.stepLL _ _ _ q237 q268) :); have q285 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q273 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q279 q284)
       (@HeckeWeil.Money.weakenEq q73 _ q71) :); have q291 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q284 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q287 q290) (@HeckeWeil.Money.weakenEq q68 _ q64) :); have q368 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q360 _ q362) q367 q92 :); have q379 := (HeckeWeil.Money.stepLL _ _ _ q368 (HeckeWeil.Money.payLe _ _ _ _ _ _ q372 q378 q88) :); have q380 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q356 q361 q97) q379 :); have q386 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 64000000 _ _ _ q77 (@HeckeWeil.Money.payRight 64000000 _ q327 q377 q77
       (@HeckeWeil.Money.payLeft 64000000 q114 q271 q326 q77 (HeckeWeil.Money.payRight _ _ _ q112 _ q264)))) (HeckeWeil.Money.payRight _ _ _ q385 _ q384) q75 :); have q410 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q392 q401 q60) (HeckeWeil.Money.payLe _ _ _ _ _ _ q404 q409 q93) :); have q414 := (fun (q107 : 0 ≤ q52) => have q303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q298 q302 (@HeckeWeil.Money.flipEq _ _
       (@HeckeWeil.Money.DB.rpQ q52 0 24 q107)) :); have q304 := (HeckeWeil.Money.stepLL _ _ _ q285 (HeckeWeil.Money.stepLL _ _ _ q291 q303) :); have q323 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.protectCut _ q322 q62 q104 q107) :); have q324 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q312 (HeckeWeil.Money.payLeft _ _ _ q301 _ q315) (HeckeWeil.Money.flipEq _ _ q323) :); have q333 := (q57 q105 q87
       (HeckeWeil.Money.protectCut _ q322 q62 q104 q107) q85 :); have q334 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q333) :); have q335 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q329
       (HeckeWeil.Money.payRight _ _ _ q328 _ q332) q334 :); have q349 := (HeckeWeil.Money.stepLT _ _ _ q335 (HeckeWeil.Money.payLt _ _ _ _ _ _ q342 q348 q98) :); have q350 := (HeckeWeil.Money.stepLT _ _ _ q304
       (HeckeWeil.Money.stepLT _ _ _ q324 q349) :); have q389 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2560000 _ _ q385 q129 (@HeckeWeil.Money.payRight 2560000 _ q383 q128 q129
       (@HeckeWeil.Money.payLeft 2560000 _ q339 q382 q129 q331))) q388 (@HeckeWeil.Money.Bridge.cmpLe _ q30 q129 (@HeckeWeil.Money.Bridge.right q30) _ q5 _ (HeckeWeil.Money.Bridge.right q5) q333 q61) :);
       have q411 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q386 q389) q410 :); have q412 := (HeckeWeil.Money.stepTT _ _ _ q350 (HeckeWeil.Money.stepTT _ _ _ q380 q411) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ q269 q412) :) :); (HeckeWeil.Money.refuteLe _ _ q414 :)
     let q421 := HeckeWeil.Money.scale 0 q52
     let q422 := HeckeWeil.Money.scale 100 q30 + HeckeWeil.Money.scale 100 q29
     let q423 := q59 + q421 + q422
     have q424 := HeckeWeil.Money.payScale 1 1 q423 (q59 + q58 + q422) q52 (@HeckeWeil.Money.payLeft 1 _ _ _ q52 (@HeckeWeil.Money.payRight 1 _ q58 q59 q52 (@HeckeWeil.Money.payLeaf 0 1 q52)))
     have q425 := HeckeWeil.Money.payScale 1 100 q423 (HeckeWeil.Money.scale 200 q5 + q421 + q422) q5 (@HeckeWeil.Money.payLeft 100 _ _ q422 q5 (@HeckeWeil.Money.payLeft 100 q59 _ q421 q5 (@HeckeWeil.Money.payLeaf 100 100 q5)))
     have q427 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q30) _ (HeckeWeil.Money.payLeaf 0 100 q29)
     have q428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5 + q421) _ q427
     have q429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 100 100 q30)
     have q430 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5 + q421) _ q429
     have q432 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q5 + q421 + (HeckeWeil.Money.scale 200 q30 + HeckeWeil.Money.scale 0 q29))
     have q433 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5) _ (HeckeWeil.Money.payLeaf 0 1 q52)
     have q434 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q30 + HeckeWeil.Money.scale 0 q29) _ q433
     have q440 := fun (q416 : q58 = q59) (q417 : q29 = q30) (q418 : 0 < q52) (q419 : q5 ≤ q29) => have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q424 q425 (HeckeWeil.Money.weakenEq _ _ q416) :);
       have q431 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q428 q430 (HeckeWeil.Money.weakenEq _ _ q417) :); have q435 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q59 _ q58 q5
       (@HeckeWeil.Money.payLeaf 100 100 q5))) (@HeckeWeil.Money.payRight 100 _ q422 _ q29 q427) q419 :); have q439 := (fun (q420 : q30 ≤ 0) => have q436 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q30 _
       (@HeckeWeil.Money.payRight 100 _ _ _ q30 q429) (@HeckeWeil.Money.payZero 100 _) q420) q435 :); have q437 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q432 q434 q418) q436 :);
       have q438 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q426 q431) q437 :); (HeckeWeil.Money.crash _ q438 :) :); (HeckeWeil.Money.refuteLe _ _ q439 :)
     have q445 := fun (q441 : 0 < q65) => have q444 := (fun (q442 : q63 ≤ 0) => have q443 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q63) q442 :); (HeckeWeil.Money.absurdLe _ _ q443 q441 :) :);
       (HeckeWeil.Money.refuteLe _ _ q444 :)
     have q451 := fun (q446 : 0 < q67) (q447 : 0 ≤ q66) => have q450 := (fun (q448 : q65 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q448 q447) q446 :); (HeckeWeil.Money.refuteLe _ _ q450 :)
     have q457 := fun (q452 : 0 < q72) (q453 : 0 ≤ q4) => have q456 := (fun (q454 : q67 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q453 q454) q452 :); (HeckeWeil.Money.refuteLe _ _ q456 :)
     have q458 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
     have q459 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q4) q458
     have q460 := HeckeWeil.Money.DB.mulNN _ _ q459 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
     have q461 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 99 q76) q460
     have q462 := HeckeWeil.Money.Translate.rdiv (Nat.cast 4) ((10 ^ 2 : ℝ) :)
     have q463 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q464 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
     have q465 := HeckeWeil.Money.NormLemma.tr _ _ _ q464 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
     have q466 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q463 q465)
     have q467 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q466) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
     have q468 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q467
     have q469 := HeckeWeil.Money.NormLemma.qp_mul 3 0 0 99 0 24 rfl
     have q470 := HeckeWeil.Money.NormLemma.tr _ _ _ q462 (HeckeWeil.Money.NormLemma.tr _ _ _ q468 q469)
     have q471 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 4 2) q470
     have q472 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q52 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q5 _)) q471
     have q473 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q472)
     have q474 := HeckeWeil.Money.NormLemma.tr _ _ _ q473 (HeckeWeil.Money.NormLemma.ticomm q3 q65)
     have q475 := HeckeWeil.Money.Translate.rdiv q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)
     have q476 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q3 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q5 * 100) 0.04))) _ q475 q474
     have q477 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q476 (HeckeWeil.Money.NormLemma.rr (q4 * q3))
     have q478 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q4 q3 _) (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ q67 (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.tr _ _ q67
       (@HeckeWeil.Money.NormLemma.ticomm q3 _) (@HeckeWeil.Money.NormLemma.tiass q65 q3 q3)))
     have q479 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) q478
     have q480 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 2 : ℝ) :)
     have q481 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q467
     have q482 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99)
     have q483 := HeckeWeil.Money.NormLemma.tr _ _ _ q480 (HeckeWeil.Money.NormLemma.tr _ _ _ q481 q482)
     have q484 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 2) q483
     have q485 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q76 (@HeckeWeil.Money.Translate.rdiv q2 q4) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) q484
     have q486 := HeckeWeil.Money.NormLemma.ticomm q76 (HeckeWeil.Money.NormLemma.qp 0 99)
     have q487 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q477 q479) (HeckeWeil.Money.NormLemma.tr _ _ _ q485 q486)
     have q492 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q4) (@HeckeWeil.Money.stepTL _ _ q4 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q4 _ q4
       (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23) (HeckeWeil.Money.NormLemma.rr q4)) (@y_big u)))
     have q493 := HeckeWeil.Money.DB.mulPP _ _ q492 (scale_pos c.q)
     have q494 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 99 q76) q493
     have q495 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.sqrtP _ (scale_pos c.q)) (HeckeWeil.Money.DB.sqrtP _ (scale_pos c.q))
     have q496 := HeckeWeil.Money.stepTL _ _ _ q44 (HeckeWeil.Money.flipEq _ _ q47)
     have q497 := HeckeWeil.Money.DB.logPosLe _ _ q496 (HeckeWeil.Money.weakenEq _ _ q47)
     have q498 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.relax _ _ (scale_pos c.q))
     have q499 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
     have q500 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
     have q501 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
     have q502 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have q503 := HeckeWeil.Money.NormLemma.tr _ _ _ q500 (HeckeWeil.Money.NormLemma.tr _ _ _ q501 q502)
     have q504 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q503
     have q505 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q504) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
     have q506 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q505
     have q507 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
     have q508 := HeckeWeil.Money.NormLemma.tr _ _ _ q499 (HeckeWeil.Money.NormLemma.tr _ _ _ q506 q507)
     have q509 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q508
     have q510 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q24) q509
     have q511 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q510
     have q512 := HeckeWeil.Money.Translate.yes _ _ q511 (y_small u)
     have q513 := HeckeWeil.Money.DB.logPosLe _ _ (@HeckeWeil.Money.stepTL _ _ q4 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q4 _ q4 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23)
       (HeckeWeil.Money.NormLemma.rr q4)) (@y_big u))) q512
     have q514 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q24)
     have q515 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q516 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q519 := fun (q1 : @Not (@LE.le ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ q3 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)) (q4 * q3)) (q2 / q4 * 0.01))) => have q488 := (HeckeWeil.Money.refuteLe _ _
       (HeckeWeil.Money.Translate.no _ _ q487 q1) :); have q489 := (HeckeWeil.Money.protectCut _ q457 (HeckeWeil.Money.stepLT _ _ _ q461 q488) q458 :); have q490 := (HeckeWeil.Money.protectCut _ q451 q489 (HeckeWeil.Money.DB.square q3) :);
       have q491 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q461 q488) :); have q517 := (HeckeWeil.Money.protectCut _ q415 (HeckeWeil.Money.protectCut _ q440) (@HeckeWeil.Money.Bridge.cmpLe _ _ _
       (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q6 2) HeckeWeil.Money.DB.onePos q17) q49 (HeckeWeil.Money.protectCut _ q445 q490) (HeckeWeil.Money.DB.mulLogP _ _ q489) q491
       (HeckeWeil.Money.DB.logPosLt _ _ q494 q488) (HeckeWeil.Money.DB.mulLogP _ _ q494) (HeckeWeil.Money.DB.mulLogP _ _ q493) (HeckeWeil.Money.DB.mulLogP _ _ q495) q497 q498 (HeckeWeil.Money.DB.rpLog _ _ _ q42 q43) q513
       (HeckeWeil.Money.DB.rpQ _ 0 99999999 q514) (@HeckeWeil.Money.DB.logPosLe _ q4 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q4 _ q4 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23)
       (HeckeWeil.Money.NormLemma.rr q4)) (@y_big u))) q515 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)
       (HeckeWeil.Money.LogConst.ratLog 0 99) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q516 (Real.log_inv q63) (HeckeWeil.Money.NormLemma.qp_pos 0 24) (HeckeWeil.Money.DB.mulScale 99 0 q5)
       (Real.log_inv q4) :); have q518 := (HeckeWeil.Money.protectCut _ q56 (HeckeWeil.Money.relax _ _ q517) :); (HeckeWeil.Money.badPair _ _ q50 q518 :)
     exact Classical.byContradiction q519)
  have k : (scale c.q / u.Y) * 0.1 ≤ pair R (c.showFlag x) := by
    rw [div_mul_eq_mul_div, ← actSlot_width]
    exact h.correlation
  refine le_trans (b := (√u.h / √u.g) * ((scale c.q / u.Y) * 0.09)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 qi2 _ _
                                                                         let q2 := scale c.q
                                                                         let q3 : ℝ := Nat.cast u.Y
                                                                         let q4 := √(g u)
                                                                         let q5 := Real.log q3
                                                                         let q6 := Real.log q4
                                                                         let q7 := HeckeWeil.Money.scale 4096000 q6
                                                                         have q8 := HeckeWeil.Money.payLeft _ _ _ q7 _ (HeckeWeil.Money.payLeaf 12288000 4096000 q5)
                                                                         let q9 := HeckeWeil.Money.scale 8192000 (Real.log 1) + HeckeWeil.Money.scale 4096000 (Real.log q3⁻¹)
                                                                         have q10 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q9 _ q8)
                                                                         let q11 := HeckeWeil.Money.scale 2048000 (Real.log (g u))
                                                                         let q12 := Real.log q4⁻¹
                                                                         let q13 := Real.log (Nat.cast (Param.r u.base))
                                                                         let q14 := HeckeWeil.Money.scale 2048000 (Real.log q13)
                                                                         let q15 := HeckeWeil.Money.scale 4096000 q12 + q14
                                                                         let q16 := Real.log √q13
                                                                         let q17 := HeckeWeil.Money.scale 4096000 q16
                                                                         let q18 := √q13 * q2
                                                                         let q19 := Real.log q18
                                                                         let q20 := HeckeWeil.Money.scale 4096000 q19
                                                                         let q21 := q17 + q20
                                                                         let q22 := q4⁻¹ * q18
                                                                         let q23 := HeckeWeil.Money.scale 4096000 (Real.log q22)
                                                                         let q24 := HeckeWeil.Money.scale 4096000 (Real.log q2) + q23
                                                                         let q25 := q21 + q24
                                                                         let q26 := q11 + q15 + q25
                                                                         let q27 := q3⁻¹ * q22
                                                                         let q28 := HeckeWeil.Money.scale 4096000 (Real.log q27)
                                                                         let q29 := Real.log (HeckeWeil.Money.NormLemma.qp 8 99 * q27)
                                                                         let q30 := HeckeWeil.Money.scale 4096000 q29
                                                                         let q31 := q28 + (q30 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 99)))
                                                                         let q32 := q3 ^ 3
                                                                         let q33 := q32⁻¹
                                                                         let q34 := HeckeWeil.Money.scale 4096000 (Real.log q32) + HeckeWeil.Money.scale 4096000 (Real.log q33)
                                                                         let q35 := Real.log (q33 * q2)
                                                                         let q36 := HeckeWeil.Money.scale 4096000 q35
                                                                         let q37 := q36 + HeckeWeil.Money.scale 6144000 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                         let q38 := q31 + (q34 + q37)
                                                                         let q39 := Real.log (Nat.cast (steps u) * q13)
                                                                         let q40 := HeckeWeil.Money.scale 2048000 q39
                                                                         let q41 := Real.log (Nat.cast (steps u))
                                                                         let q42 := HeckeWeil.Money.scale 2048000 q41 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))
                                                                         let q43 := q40 + q42
                                                                         let q44 := q43 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                         let q45 := q38 + q44
                                                                         have q46 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q10)
                                                                         have q47 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log q3⁻¹)
                                                                         have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log 1)) _ q47
                                                                         have q49 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 q5 + q7) _ q48
                                                                         have q50 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q49
                                                                         have q51 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q50)
                                                                         have q52 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q46) q51 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q3))
                                                                         have q53 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 q5) _ (HeckeWeil.Money.payLeaf 4096000 4096000 q6)
                                                                         let q54 := HeckeWeil.Money.scale 8192000 (Real.log q3⁻¹)
                                                                         let q55 := HeckeWeil.Money.scale 8192000 (Real.log 1) + q54
                                                                         have q56 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q55 _ q53)
                                                                         have q57 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q56)
                                                                         have q58 := HeckeWeil.Money.payLeft _ _ _ q25 _ (@HeckeWeil.Money.payRight 4096000 q15 _ q11 q12 (@HeckeWeil.Money.payLeft 4096000 _ _ q14 q12
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 q12)))
                                                                         let q59 := HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q55 + (HeckeWeil.Money.scale 16384000 q5 + HeckeWeil.Money.scale 8192000 q6))
                                                                         have q60 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q58)
                                                                         have q61 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q57) q60 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q4))
                                                                         have q62 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 q6) _ (HeckeWeil.Money.payLeaf 4096000 12288000 q5)
                                                                         have q63 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q55 _ q62)
                                                                         let q64 := HeckeWeil.Money.scale 8192000 q12 + q14
                                                                         let q65 := q11 + q64
                                                                         let q66 := q65 + q25
                                                                         have q67 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q63)
                                                                         let q68 := HeckeWeil.Money.scale 4096000 q5 + HeckeWeil.Money.scale 8192000 q6
                                                                         let q69 := q55 + q68
                                                                         let q70 := HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q69 + q66
                                                                         have q71 := HeckeWeil.Money.payScale 4096000 3 (q70 + q45) (q59 + q66 + q45) q5 q67
                                                                         have q72 := HeckeWeil.Money.payRight _ _ _ q31 _ (@HeckeWeil.Money.payLeft 4096000 q34 _ q37 _ (@HeckeWeil.Money.payLeft 4096000 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 _)))
                                                                         have q73 := HeckeWeil.Money.payRight _ _ _ q70 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q72)
                                                                         have q74 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q3 3)
                                                                         have q75 := HeckeWeil.Money.stepLL _ _ _ q61 (HeckeWeil.Money.payLe _ _ _ _ _ _ q71 q73 q74)
                                                                         have q76 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log q32)) _ (HeckeWeil.Money.payLeaf 0 4096000 (Real.log q33))
                                                                         have q77 := HeckeWeil.Money.payRight _ _ _ q31 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q76)
                                                                         have q78 := HeckeWeil.Money.payRight _ _ _ q70 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q77)
                                                                         have q79 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log q32)
                                                                         have q80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q33)) _ q79
                                                                         have q81 := HeckeWeil.Money.payRight _ _ _ q31 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q80)
                                                                         have q82 := HeckeWeil.Money.payRight _ _ _ q70 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q81)
                                                                         have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ q78 (HeckeWeil.Money.payNeg _ _ _ _ q82) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q32))
                                                                         have q84 := HeckeWeil.Money.payLeaf 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 61440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                         have q85 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q84
                                                                         have q86 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q69 _ q85)
                                                                         let q87 := HeckeWeil.Money.scale 4096000 (Real.log q32) + HeckeWeil.Money.scale 0 (Real.log q33)
                                                                         let q88 := q31 + (q87 + q37) + q44
                                                                         let q89 := HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q69 + q66
                                                                         let q90 := q89 + q88
                                                                         have q91 := HeckeWeil.Money.payScale 6144000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q90 (q70 + q88) 1
                                                                           (HeckeWeil.Money.payLeft _ _ _ q88 _ q86)
                                                                         have q92 := HeckeWeil.Money.payLeaf 6144000 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                         have q93 := HeckeWeil.Money.payLeft _ _ _
                                                                           (HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ q92
                                                                         have q94 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1) _ q93
                                                                         have q95 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q69 _ q94)
                                                                         have q96 := HeckeWeil.Money.payScale 6144000 1 q90
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 12288000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q69 + q66 + q88)
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                           (HeckeWeil.Money.payLeft _ _ _ q88 _ q95)
                                                                         have q97 := HeckeWeil.Money.payLe _ _ _ _ _ _ q91 q96 (@HeckeWeil.Money.flipEq _ _
                                                                           (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                                         have q98 := HeckeWeil.Money.payRight _ _ _ q31 _ (@HeckeWeil.Money.payRight 6144000 q37 _ q87 _ (@HeckeWeil.Money.payRight 6144000 _ _ q36 _
                                                                           (@HeckeWeil.Money.payLeaf 6144000 6144000 _)))
                                                                         have q99 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q98)
                                                                         have q100 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q88 _ q95) q99 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                                         have q101 := HeckeWeil.Money.stepLL _ _ _ q83 (HeckeWeil.Money.stepLL _ _ _ q97 q100)
                                                                         have q102 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q52 q75) q101
                                                                         have q103 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 8192000 _ q55 q68 _ (@HeckeWeil.Money.payLeft 8192000 _ _ q54 _
                                                                           (@HeckeWeil.Money.payLeaf 0 8192000 _)))
                                                                         let q104 := q87 + (q36 + HeckeWeil.Money.scale 12288000 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                                         let q105 := q31 + q104
                                                                         have q106 := HeckeWeil.Money.payLeft _ _ _ (q105 + q44) _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q103)
                                                                         have q107 := HeckeWeil.Money.payLe _ _ _ _ _ _ q106 (@HeckeWeil.Money.payZero 8192000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                                         have q108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payRight 4096000 _ q42 q40 _ (@HeckeWeil.Money.payRight 4096000 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 0 4096000 _)))
                                                                         let q109 := HeckeWeil.Money.scale 0 (Real.log 1) + q54 + q68
                                                                         let q110 := HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q109 + q66
                                                                         have q111 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q108)
                                                                         have q112 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                         have q113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q112
                                                                         have q114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0))) _ q113
                                                                         have q115 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q114)
                                                                         have q116 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q110 _ q115)
                                                                         have q117 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 99))
                                                                         have q118 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q117)
                                                                         let q119 := q40 + (HeckeWeil.Money.scale 2048000 q41 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)))
                                                                         have q120 := HeckeWeil.Money.payLeft _ _ _ (q119 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 8192000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q118)
                                                                         have q121 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q111 q116) (HeckeWeil.Money.payRight _ _ _ q110 _ q120)
                                                                           (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 8 99))
                                                                         have q122 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                         have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q122
                                                                         have q124 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0))) _ q123
                                                                         let q125 := q28 + (q30 + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 99)))
                                                                         let q126 := q125 + q104
                                                                         have q127 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q124)
                                                                         let q128 := q126 + (q119 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))))
                                                                         let q129 := q126 + (q119 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))))
                                                                         let q130 := q110 + q129
                                                                         have q131 := HeckeWeil.Money.payScale 4096000 1 (q110 + q128) q130 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q110 _ q127)
                                                                         have q132 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                         have q133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q132
                                                                         have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) _ q133
                                                                         have q135 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q134)
                                                                         have q136 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q131 (HeckeWeil.Money.payRight _ _ _ q110 _ q135)
                                                                         have q137 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4096000 _ _ q110 _ (@HeckeWeil.Money.payRight 4096000 _ _ _ _
                                                                           (@HeckeWeil.Money.payRight 4096000 _ _ q119 _ q114))) q136 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                                         have q138 := HeckeWeil.Money.stepLL _ _ _ q107 (HeckeWeil.Money.stepLL _ _ _ q121 q137)
                                                                         have q139 := HeckeWeil.Money.payLeaf 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000 8192000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q139
                                                                         have q141 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1) _ q140
                                                                         have q142 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q109 _ q141)
                                                                         have q143 := HeckeWeil.Money.payScale 4096000 2 q130
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q109 + q66 + q129) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q129 _ q142)
                                                                         have q144 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeaf 0 4096000 (Real.log 1))
                                                                         have q145 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q144)
                                                                         have q146 := HeckeWeil.Money.payLeft _ _ _ q129 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q145)
                                                                         have q147 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q110 _ q135) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q143 q146)
                                                                           (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                                         have q148 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                         have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q148
                                                                         have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) _ q149
                                                                         have q151 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q150)
                                                                         let q152 := HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 4096000 (Real.log 1) + q54 + q68) + q66
                                                                         let q153 := q119 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                         let q154 := q126 + q153
                                                                         have q155 := HeckeWeil.Money.payScale 4096000 2 (q152 + q128) (q152 + q154) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q152 _ q151)
                                                                         have q156 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 4096000 _ q55 q68 _ (@HeckeWeil.Money.payLeft 4096000 _ _ q54 _
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 _)))
                                                                         have q157 := HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q156)
                                                                         have q158 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4096000 q128 q129 _ _ q127) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q155 q157)
                                                                           (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 24 4 2 0 rfl))
                                                                         have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12288000 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                                           (HeckeWeil.Money.payLeaf 0 4096000 q35)
                                                                         have q160 := HeckeWeil.Money.payRight _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q159)
                                                                         let q161 := HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q69
                                                                         let q162 := q161 + q66
                                                                         have q163 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q153 _ q160)
                                                                         let q164 := HeckeWeil.Money.scale 0 q35
                                                                         have q165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log q32)) _ (HeckeWeil.Money.payLeaf 0 4096000 (Real.log q33))
                                                                         have q166 := HeckeWeil.Money.payLeft _ _ _ (q164 + HeckeWeil.Money.scale 12288000 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q165
                                                                         have q167 := HeckeWeil.Money.payLeft _ _ _ q153 _ (HeckeWeil.Money.payRight _ _ _ q125 _ q166)
                                                                         have q168 := HeckeWeil.Money.payRight _ _ _ q65 _ (@HeckeWeil.Money.payRight 4096000 q24 _ q21 _ (@HeckeWeil.Money.payLeft 4096000 _ _ q23 _
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 _)))
                                                                         let q169 := q34 + (q164 + HeckeWeil.Money.scale 12288000 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                                         let q170 := q125 + q169
                                                                         let q171 := q170 + q153
                                                                         have q172 := HeckeWeil.Money.payLeft _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q168)
                                                                         have q173 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q162 _ q167) q172
                                                                         have q174 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                         have q175 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                           (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                           (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                         have q176 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q175
                                                                         have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ q176 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                         have q178 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q177
                                                                         have q179 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q178) (HeckeWeil.Money.NormLemma.rr q3)
                                                                         have q180 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q179 (y_big u))
                                                                         have q181 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q3 1) q180
                                                                         have q182 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q32) q181
                                                                         have q183 := HeckeWeil.Money.DB.mulPP _ _ q182 (scale_pos c.q)
                                                                         have q184 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q183)
                                                                         let q185 := HeckeWeil.Money.scale 8192000 (Real.log q2) + q23
                                                                         let q186 := q21 + q185
                                                                         have q187 := HeckeWeil.Money.payLeft _ _ _ q186 _ (@HeckeWeil.Money.payRight 2048000 _ q64 q11 _ (@HeckeWeil.Money.payRight 2048000 _ q14 _ _
                                                                           (@HeckeWeil.Money.payLeaf 0 2048000 _)))
                                                                         have q188 := HeckeWeil.Money.payLeft _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q187)
                                                                         let q189 := q11 + (HeckeWeil.Money.scale 8192000 q12 + HeckeWeil.Money.scale 0 (Real.log q13))
                                                                         have q190 := HeckeWeil.Money.payRight _ _ _ q189 _ (@HeckeWeil.Money.payLeft 4096000 q21 _ q185 q16 (@HeckeWeil.Money.payLeft 4096000 q17 _ q20 q16
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 q16)))
                                                                         have q191 := HeckeWeil.Money.payLeft _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q190)
                                                                         let q192 := HeckeWeil.Money.scale 8192000 q16 + q20 + q185
                                                                         let q193 := q161 + (q189 + q192)
                                                                         have q194 := HeckeWeil.Money.payScale 2048000 2 (q161 + (q189 + q186) + q171) (q193 + q171) q16 q191
                                                                         let q196 : ℝ := Nat.cast u.base.t
                                                                         have q200 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q196)
                                                                         have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q196)) :) _ q200
                                                                         have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q13) _ q201
                                                                         have q203 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q196) :)
                                                                         have q204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q196)) _ q203
                                                                         have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q13) _ q204
                                                                         have q211 := fun (q195 : (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q196) = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q196 :)) (q197 : (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0 ^ q196) ≤ q13 :)) (q198 : 0 < Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q196) =>
                                                                           have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q202 q205 (HeckeWeil.Money.flipEq _ _ q195) :); have q207 := (HeckeWeil.Money.stepLL _ _ _ q206
                                                                           (@HeckeWeil.Money.payLe 1 _ _ _ _ q13 q205 (@HeckeWeil.Money.payLeft 1 _ _ _ q13 (@HeckeWeil.Money.payLeaf 1 1 q13)) q197) :); have q210 := (fun (q199 : q13 ≤ 0) =>
                                                                           have q208 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ _ q201) q198)
                                                                           (@HeckeWeil.Money.payLe 1 _ _ _ q13 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q13 (@HeckeWeil.Money.payLeaf 1 1 q13)) (@HeckeWeil.Money.payZero 1 _) q199) :);
                                                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q207 q208) :) :); (HeckeWeil.Money.refuteLe _ _ q210 :)
                                                                         have q212 := HeckeWeil.Money.DB.rpPos _ q196 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                         have q213 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                         have q214 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q196 q196 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q196)))
                                                                         have q215 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q213 q214) (Param.r_eq u.base)
                                                                         have q216 := HeckeWeil.Money.DB.logPosLe _ _ q212 (HeckeWeil.Money.flipEq _ _ q215)
                                                                         have q225 := fun (q217 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q218 : HeckeWeil.Money.scale 10000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q220 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                           (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                           (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q217 :);
                                                                           have q221 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 0 48045692 _))) q218 :); have q224 := (fun (q219 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                           have q222 := (HeckeWeil.Money.stepTL _ _ _ q221 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q219) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q220 q222) :) :);
                                                                           (HeckeWeil.Money.refuteLe _ _ q224 :)
                                                                         have q226 := HeckeWeil.Money.protectCut _ q225 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                         have q227 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q196 _ q196
                                                                           (HeckeWeil.Money.NormLemma.co Real.exp _ _ q178) (@HeckeWeil.Money.NormLemma.rr q196)) (@Param.t_big _))
                                                                         have q228 := HeckeWeil.Money.protectCut _ q211 (@HeckeWeil.Money.DB.rpLog _ q196 _ (@HeckeWeil.Money.NormLemma.ticomm q196 _) (@HeckeWeil.Money.relax _ _
                                                                           (@HeckeWeil.Money.NormLemma.qp_pos 1 0))) q216 (HeckeWeil.Money.DB.mulPP _ _ q226 q227)
                                                                         have q229 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.relax _ _ q228)
                                                                         have q230 := HeckeWeil.Money.payLe _ _ _ _ _ _ q188 q194 (HeckeWeil.Money.flipEq _ _ q229)
                                                                         have q231 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q173 q184) q230
                                                                         have q232 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q147 q158) q231
                                                                         have q233 := HeckeWeil.Money.stepLL _ _ _ q102 (HeckeWeil.Money.stepLL _ _ _ q138 q232)
                                                                         have q234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 q41 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))) _
                                                                           (HeckeWeil.Money.payLeaf 0 2048000 q39)
                                                                         have q235 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q234
                                                                         have q236 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q170 _ q235)
                                                                         have q237 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))) _ (HeckeWeil.Money.payLeaf 2048000 2048000 q41)
                                                                         let q238 := HeckeWeil.Money.scale 0 q39
                                                                         have q239 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payRight _ _ _ q238 _ q237)
                                                                         have q240 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q170 _ q239)
                                                                         have q241 := HeckeWeil.Money.payLeft _ _ _ q192 _ (@HeckeWeil.Money.payRight 2048000 _ q64 q11 _ (@HeckeWeil.Money.payRight 2048000 _ q14 _ _
                                                                           (@HeckeWeil.Money.payLeaf 0 2048000 _)))
                                                                         let q242 := q238 + (HeckeWeil.Money.scale 4096000 q41 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))) + (HeckeWeil.Money.scale 4096000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                         let q243 := q170 + q242
                                                                         have q244 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q241)
                                                                         have q245 := HeckeWeil.Money.NormLemma.rr (Nat.cast (steps u))
                                                                         have q246 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) q245
                                                                         have q247 := HeckeWeil.Money.Translate.yes _ _ q246 (And.left (steps_bounds u))
                                                                         have q248 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q247
                                                                         have q249 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q248 q228)
                                                                         have q250 := HeckeWeil.Money.payLe _ _ _ _ _ _ q236 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q240 q244) (HeckeWeil.Money.weakenEq _ _ q249)
                                                                         have q251 := HeckeWeil.Money.payRight _ _ _ q65 _ (@HeckeWeil.Money.payLeft 4096000 q21 _ q24 q16 (@HeckeWeil.Money.payLeft 4096000 q17 _ q20 q16
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 q16)))
                                                                         have q252 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q251)
                                                                         have q253 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log q2)
                                                                         have q254 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 q16 + q20) _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q253)
                                                                         have q255 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payRight _ _ _ q65 _ q254)
                                                                         have q256 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q252 (HeckeWeil.Money.payLeft _ _ _ q243 _ q255)
                                                                         have q257 := HeckeWeil.Money.payRight _ _ _ q65 _ (@HeckeWeil.Money.payLeft 4096000 q21 _ q24 q19 (@HeckeWeil.Money.payRight 4096000 q20 _ q17 q19
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 q19)))
                                                                         have q258 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q161 _ q257)
                                                                         have q259 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.sqrtP _ q228) (scale_pos c.q)
                                                                         have q260 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q259)
                                                                         let q261 := q65 + (q17 + HeckeWeil.Money.scale 8192000 q19 + q24)
                                                                         have q262 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 4096000 _ q68 q55 q6 (@HeckeWeil.Money.payRight 4096000 q7 _ _ q6
                                                                           (HeckeWeil.Money.payLeaf 4096000 4096000 q6)))
                                                                         have q263 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q261 _ q262)
                                                                         let q264 := HeckeWeil.Money.scale 4096000 q5 + q7
                                                                         let q265 := HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q55 + q264)
                                                                         have q266 := HeckeWeil.Money.payScale 2048000 2 (q265 + q261 + q243) (q161 + q261 + q243) q6 q263
                                                                         have q267 := HeckeWeil.Money.payLeaf 2048000 2048000 (Real.log (g u))
                                                                         have q268 := HeckeWeil.Money.payLeft _ _ _ (q17 + HeckeWeil.Money.scale 8192000 q19 + q24) _ (HeckeWeil.Money.payLeft _ _ _ q64 _ q267)
                                                                         have q269 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q265 _ q268)
                                                                         have q270 := HeckeWeil.Money.DB.sqrtLog _ (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.DB.mulNN _ q13 (@HeckeWeil.Money.Translate.nn _ _ q245)
                                                                           (HeckeWeil.Money.relax _ _ q228)) (@HeckeWeil.Money.flipEq _ _ (@g_eq u)))
                                                                         have q271 := HeckeWeil.Money.payLe _ _ _ _ _ _ q266 q269 (HeckeWeil.Money.weakenEq _ _ q270)
                                                                         have q272 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q256 q258 q260) q271
                                                                         have q273 := HeckeWeil.Money.payLeft _ _ _ q14 _ (HeckeWeil.Money.payLeaf 4096000 4096000 q12)
                                                                         have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (g u))) _ q273
                                                                         have q275 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q274)
                                                                         have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (g u)) + q64) _ (@HeckeWeil.Money.payLeft 4096000 q21 _ q24 q19
                                                                           (@HeckeWeil.Money.payRight 4096000 q20 _ q17 q19 (@HeckeWeil.Money.payLeaf 4096000 4096000 q19)))
                                                                         have q277 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q265 _ q276)
                                                                         have q278 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q275) q277
                                                                         let q279 := HeckeWeil.Money.scale 4096000 (Real.log (g u)) + q15
                                                                         have q280 := HeckeWeil.Money.payRight _ _ _ q279 _ (@HeckeWeil.Money.payRight 4096000 q24 _ q21 _ (@HeckeWeil.Money.payRight 4096000 q23 _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 _)))
                                                                         have q281 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q265 _ q280)
                                                                         have q282 := HeckeWeil.Money.DB.sqrtP _ (@HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.mulPP _ _ q248 q228) (@HeckeWeil.Money.flipEq _ _ (@g_eq u)))
                                                                         have q283 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q4) q282
                                                                         have q284 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q283 q259)
                                                                         have q285 := HeckeWeil.Money.payLe _ _ _ _ _ _ q278 q281 (HeckeWeil.Money.flipEq _ _ q284)
                                                                         let q286 := q279 + q25
                                                                         have q287 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q264 _ q48)
                                                                         have q288 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q287)
                                                                         have q289 := HeckeWeil.Money.payLeft _ _ _ q242 _ (@HeckeWeil.Money.payLeft 4096000 q125 _ q169 _ (@HeckeWeil.Money.payLeft 4096000 q28 _ _ _
                                                                           (@HeckeWeil.Money.payLeaf 4096000 4096000 _)))
                                                                         let q290 := q9 + q264
                                                                         let q291 := HeckeWeil.Money.scale 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q290 + q286
                                                                         have q292 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q3) q180
                                                                         have q293 := HeckeWeil.Money.DB.mulPP _ _ q292 (HeckeWeil.Money.DB.mulPP _ _ q283 q259)
                                                                         have q294 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q293)
                                                                         have q295 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q288 q281) (HeckeWeil.Money.payRight _ _ _ q291 _ q289) q294
                                                                         have q296 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4096000 _ q243 q291 _ (@HeckeWeil.Money.payLeft 4096000 _ q170 q242 _
                                                                           (@HeckeWeil.Money.payLeft 4096000 q31 q125 q169 _ q118))) (HeckeWeil.Money.payRight _ _ _ q291 _ q289)
                                                                         have q297 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 99))) _
                                                                           (HeckeWeil.Money.payLeaf 4096000 4096000 q29)
                                                                         have q298 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q297)
                                                                         have q299 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q298)
                                                                         have q300 := HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q27 _ (@HeckeWeil.Money.DB.scaleSame 8 99 q27) q293)
                                                                         have q301 := HeckeWeil.Money.payLe _ _ _ _ _ _ q296 q299 (HeckeWeil.Money.flipEq _ _ q300)
                                                                         have q302 := HeckeWeil.Money.payLeaf 0 425840639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1
                                                                         have q303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q302
                                                                         have q304 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q303)
                                                                         let q305 := q28 + (HeckeWeil.Money.scale 8192000 q29 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 99)))
                                                                         let q306 := q305 + q169
                                                                         let q307 := q306 + q242
                                                                         let q308 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q290 + q286 + q307
                                                                         have q309 := HeckeWeil.Money.payScale 61439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990135764 6931 q308
                                                                           (q291 + q307) 1 (HeckeWeil.Money.payLeft _ _ _ q307 _ q304)
                                                                         have q310 := HeckeWeil.Money.payLeaf 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901393046000 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901357640000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q310
                                                                         have q312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q311
                                                                         have q313 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q312)
                                                                         let q314 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1228799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999802750686000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q290 + q286 + q307
                                                                         have q315 := HeckeWeil.Money.payScale 61439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990135764 10000 q308 q314
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q307 _ q313)
                                                                         have q316 := HeckeWeil.Money.payLt _ _ _ _ _ _ q309 q315 HeckeWeil.Money.LogConst.lower
                                                                         have q317 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q285 q295) (HeckeWeil.Money.stepLT _ _ _ q301 q316)
                                                                         have q318 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q250 q272) q317
                                                                         have q319 := HeckeWeil.Money.payLeaf 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901378816000 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901371870000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q319
                                                                         have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q320
                                                                         have q322 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q321)
                                                                         let q323 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901378816000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q290 + q286 + q307
                                                                         have q324 := HeckeWeil.Money.payScale 61439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990137187 10000 q323 q314
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q307 _ q322)
                                                                         have q325 := HeckeWeil.Money.payLeaf 0 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1
                                                                         have q326 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901378816000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q325
                                                                         have q327 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q326)
                                                                         let q328 := HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901378816000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q290 + q286 + q307
                                                                         have q329 := HeckeWeil.Money.payScale 61439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990137187 6932 q323 q328 1
                                                                           (HeckeWeil.Money.payLeft _ _ _ q307 _ q327)
                                                                         have q330 := HeckeWeil.Money.payLt _ _ _ _ _ _ q324 q329 HeckeWeil.Money.LogConst.upper
                                                                         have q331 := HeckeWeil.Money.payLeaf 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901365832000 12984000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q331
                                                                         have q333 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1) _ q332
                                                                         have q334 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q333)
                                                                         let q335 := HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901365832000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q290 + q286
                                                                         let q336 := q335 + q307
                                                                         have q337 := HeckeWeil.Money.payScale 1000 12984 q336 q328 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q307 _ q334)
                                                                         have q338 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))
                                                                         have q339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 q41) _ q338
                                                                         have q340 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payRight _ _ _ q238 _ q339)
                                                                         have q341 := HeckeWeil.Money.payRight _ _ _ q335 _ (HeckeWeil.Money.payRight _ _ _ q306 _ q340)
                                                                         let q342 := q238 + (HeckeWeil.Money.scale 4096000 q41 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))) + (HeckeWeil.Money.scale 4096000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                         have q343 := HeckeWeil.Money.payScale 1000 4096 q336 (q335 + (q306 + q342)) (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) q341
                                                                         have q344 := HeckeWeil.Money.LogConst.powBound 1 8 12984 4096 rfl
                                                                         have q345 := HeckeWeil.Money.payLeaf 6144000 6144000 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                         have q346 := HeckeWeil.Money.payRight _ _ _ q34 _ (HeckeWeil.Money.payRight _ _ _ q164 _ q345)
                                                                         have q347 := HeckeWeil.Money.payLeft _ _ _ q342 _ (HeckeWeil.Money.payRight _ _ _ q305 _ q346)
                                                                         have q348 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901365832000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 6144000 q264 _ q9 q5 (@HeckeWeil.Money.payLeft 6144000 _ _ q7 q5
                                                                           (@HeckeWeil.Money.payLeaf 4096000 6144000 q5)))
                                                                         let q349 := q34 + (q164 + HeckeWeil.Money.scale 6144000 (Real.log (Real.exp
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                                         let q350 := q305 + q349
                                                                         have q351 := HeckeWeil.Money.payLeft _ _ _ (q350 + q342) _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q348)
                                                                         have q352 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q335 _ q347) q351 (@HeckeWeil.Money.DB.logPosLe _ q3 (@Real.exp_pos _)
                                                                           (HeckeWeil.Money.Translate.yes _ _ q179 (y_big u)))
                                                                         have q353 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q343 q344) q352
                                                                         have q354 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payRight 2048000 q42 _ q238 q41 (@HeckeWeil.Money.payLeft 2048000 _ _ _ q41
                                                                           (HeckeWeil.Money.payLeaf 2048000 2048000 q41)))
                                                                         have q355 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901365832000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q9 + (HeckeWeil.Money.scale 10240000 q5 + q7)) + q286) _ (HeckeWeil.Money.payRight _ _ _ q350 _ q354)
                                                                         have q356 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901365832000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 2048000 _ _ q9 q5 (@HeckeWeil.Money.payLeft 2048000 _ _ q7 q5
                                                                           (@HeckeWeil.Money.payLeaf 10240000 2048000 q5)))
                                                                         let q357 := q350 + (q238 + q42 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))))
                                                                         have q358 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q356)
                                                                         have q359 := HeckeWeil.Money.Translate.n_le _ _ _ _ q245 (HeckeWeil.Money.NormLemma.rr q3)
                                                                         have q360 := HeckeWeil.Money.Translate.yes _ _ q359 (And.right (steps_bounds u))
                                                                         have q361 := HeckeWeil.Money.payLe _ _ _ _ _ _ q355 q358 (HeckeWeil.Money.DB.logPosLe _ _ q248 q360)
                                                                         let q362 := q9 + (HeckeWeil.Money.scale 12288000 q5 + q7)
                                                                         let q363 := HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901365832000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q362
                                                                         have q364 := HeckeWeil.Money.payRight _ _ _ q363 _ (@HeckeWeil.Money.payLeft 2048000 _ q279 q25 _ (@HeckeWeil.Money.payLeft 2048000 q11 _ q15 _ q267))
                                                                         let q365 := q363 + q26
                                                                         have q366 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payLeaf 0 2048000 q39)
                                                                         have q367 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q366
                                                                         have q368 := HeckeWeil.Money.payRight _ _ _ q365 _ (HeckeWeil.Money.payRight _ _ _ q350 _ q367)
                                                                         have q369 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.mulPP _ _ q248 q228) (@HeckeWeil.Money.flipEq _ _ (@g_eq u))
                                                                         have q370 := HeckeWeil.Money.weakenEq _ (Nat.cast (steps u) * q13) (g_eq u)
                                                                         have q371 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q364) q368 (HeckeWeil.Money.DB.logPosLe _ _ q369 q370)
                                                                         let q372 := q43 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 4096000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 16384000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                         have q373 := HeckeWeil.Money.payLeft _ _ _ q372 _ (@HeckeWeil.Money.payRight 4096000 q349 _ q31 q35 (@HeckeWeil.Money.payRight 4096000 _ q37 q34 q35
                                                                           (@HeckeWeil.Money.payLeft 4096000 q164 q36 _ q35 (HeckeWeil.Money.payLeaf 0 4096000 q35))))
                                                                         have q374 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                                         have q375 := HeckeWeil.Money.NormLemma.tr _ _ _ q374 (HeckeWeil.Money.NormLemma.rpnat q3 2)
                                                                         have q376 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q3 3) q375
                                                                         have q377 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q376)
                                                                         have q378 := HeckeWeil.Money.NormLemma.tr _ _ _ q377 (HeckeWeil.Money.NormLemma.ticomm q2 q33)
                                                                         have q379 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q2 (q3 ^ 3 :)) q378
                                                                         have q380 := HeckeWeil.Money.Translate.rdiv (Nat.cast 9) ((10 ^ 2 : ℝ) :)
                                                                         have q381 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                         have q382 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
                                                                         have q383 := HeckeWeil.Money.NormLemma.tr _ _ _ q382 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
                                                                         have q384 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q381 q383)
                                                                         have q385 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q384) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
                                                                         have q386 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q385
                                                                         have q387 := HeckeWeil.Money.NormLemma.qp_mul 8 0 0 99 8 99 rfl
                                                                         have q388 := HeckeWeil.Money.NormLemma.tr _ _ _ q380 (HeckeWeil.Money.NormLemma.tr _ _ _ q386 q387)
                                                                         have q389 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 2) q388
                                                                         have q390 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv q2 q3)
                                                                           (@HeckeWeil.Money.NormLemma.ticomm q2 _)) q389
                                                                         have q391 := HeckeWeil.Money.NormLemma.tr _ _ _ q390 (@HeckeWeil.Money.NormLemma.ticomm _ _)
                                                                         have q392 := HeckeWeil.Money.Translate.rdiv (√(ParamV.h u)) q4
                                                                         have q393 := HeckeWeil.Money.NormLemma.tr _ (√q13 * q4⁻¹) _ q392 (HeckeWeil.Money.NormLemma.ticomm √q13 (q4⁻¹))
                                                                         have q394 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q393 q391
                                                                         have q395 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 8 99)
                                                                         have q396 := HeckeWeil.Money.NormLemma.tiass (q3⁻¹) q2 (q4⁻¹ * √q13)
                                                                         have q397 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (q3⁻¹)) (@HeckeWeil.Money.NormLemma.tr _ _ q22
                                                                           (@HeckeWeil.Money.NormLemma.ticomm q2 _) (@HeckeWeil.Money.NormLemma.tiass _ _ q2))
                                                                         have q398 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q395 (HeckeWeil.Money.NormLemma.tr _ _ _ q396 q397)
                                                                         have q399 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) q398
                                                                         have q400 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) q399
                                                                         have q401 := HeckeWeil.Money.Translate.r_le _ _ _ _ q379 (HeckeWeil.Money.NormLemma.tr _ _ _ q394 q400)
                                                                         let q405 := q365 + q45
                                                                         have q406 := HeckeWeil.Money.payScale 2000 4096 q405 (q365 + (q38 + q372)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                           (@HeckeWeil.Money.payRight 8192000 q45 _ q365 _ (@HeckeWeil.Money.payRight 8192000 q44 q372 q38 _ (@HeckeWeil.Money.payRight 8192000 _ _ q43 _ q150)))
                                                                         have q407 := HeckeWeil.Money.payLeaf 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901365832000 19022000 (Real.log
                                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                         have q408 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q407
                                                                         have q409 := HeckeWeil.Money.payRight _ _ _
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1) _ q408
                                                                         have q410 := HeckeWeil.Money.payLeft _ _ _ q26 _ (HeckeWeil.Money.payLeft _ _ _ q362 _ q409)
                                                                         have q411 := HeckeWeil.Money.payScale 2000 9511 q405
                                                                           (HeckeWeil.Money.scale 425902079999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999931630980284 1 + (HeckeWeil.Money.scale 6144000
                                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999901384854000
                                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q362 + q26 + q45) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q45 _ q410)
                                                                         have q412 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
                                                                         have q417 := fun (q1 : (¬q2 / q3 ^ 3 ≤ √(ParamV.h u) / q4 * (q2 / q3 * 0.09) :)) => have q402 := (HeckeWeil.Money.refuteLe _ _
                                                                           (HeckeWeil.Money.Translate.no _ _ q401 q1) :); have q403 := (HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.Same.pos q27 _
                                                                           (@HeckeWeil.Money.DB.scaleSame 8 99 q27) q293) q402 :); have q404 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4096000 _ _ q365 q29
                                                                           (@HeckeWeil.Money.payLeft 4096000 _ q350 _ q29 (@HeckeWeil.Money.payLeft 4096000 q31 q305 q349 q29 (HeckeWeil.Money.payRight _ _ _ q28 _ q297))))
                                                                           (HeckeWeil.Money.payRight _ _ _ q365 _ q373) q403 :); have q413 := (HeckeWeil.Money.stepTL _ _ _ q404 (HeckeWeil.Money.payLe _ _ _ _ _ _ q406 q411 q412) :);
                                                                           have q414 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q361 q371) q413 :); have q415 := (HeckeWeil.Money.stepTT _ _ _
                                                                           (HeckeWeil.Money.stepTL _ _ _ q330 q353) q414 :); have q416 := (HeckeWeil.Money.stepLT _ _ _ q233 (HeckeWeil.Money.stepTT _ _ _ q318 q415) :);
                                                                           (HeckeWeil.Money.crash _ q416 :)
                                                                         exact Classical.byContradiction q417)) ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [err,k]) (by positivity)

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
