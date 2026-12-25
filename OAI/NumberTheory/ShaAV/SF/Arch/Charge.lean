-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.DescentData
import OAI.NumberTheory.ShaFiniteness.Arch.ChargeStep

/- Modified from ShaFiniteness.Arch.Charge; see also credits in ShaFiniteness. -/

/-!
# Step charge bound for formal tests
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits Jets OAI.NumberTheory.HeckeWeil.AR ParamV

lemma chargeV [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : Square D.script}
    (t : Tape S) [t.Valid] (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
    {M : Type} (l : LayoutV u M) :
    StepChargeV t J W l := by
  intro i β axis z hz cz fz z' R
  have hc : InCap (-(C0+r0)) C0 ((blocksV t W).add z (fullV u)) := by
    refine Blocks.mix_cap _ fun k => (cz.shift (tilt _ k)).mono ?_ ?_
    · linarith only [tilt_large k]
    · linarith only [tilt_nonpos k]
  have h := W.testO_flow J i axis l β
  rw [mul_add, ← add_assoc]
  refine (t.spread_ht_step W.coarseProbe h.good ((W.testO_eligible ..).act t)
    (fun k => mul_nonpos_of_nonneg_of_nonpos (fund_posV u W.pos).le (tilt_nonpos k))
    (show 0 ≤ fundV u s * blurV u by (set_option backward.isDefEq.respectTransparency false in
                                      let q3 := (HeckeWeil.Money.NormLemma.qp 99 0 * Real.log (Nat.cast (Param.r u.base))) ^ 4
                                      let q4 := q3 * s
                                      have q9 := fun (q2 : q4 < 0) (q5 : 0 ≤ q3) => have q8 := (fun (q6 : 0 ≤ s) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q5 q6) q2 :); (HeckeWeil.Money.refuteLe _ _ q8 :)
                                      let q11 := P u ^ 88000
                                      have q16 := fun (q10 : q11⁻¹ * q4 < 0) (q12 : 0 ≤ q11⁻¹) => have q15 := (fun (q13 : 0 ≤ q4) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q12 q13) q10 :);
                                        (HeckeWeil.Money.refuteLe _ _ q15 :)
                                      have q17 := HeckeWeil.Money.NormLemma.rr (Real.log (Nat.cast (Param.r u.base)))
                                      have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q17 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                      have q19 := HeckeWeil.Money.NormLemma.ticomm (Real.log (Nat.cast (Param.r u.base))) (HeckeWeil.Money.NormLemma.qp 99 0)
                                      have q20 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q18 q19) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                      have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@HeckeWeil.Money.NormLemma.rpnat _ 3)
                                      have q22 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Real.log (Nat.cast (Param.r u.base)) * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN
                                        (L u) 4) q21
                                      have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q22
                                      have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ q23 (HeckeWeil.Money.NormLemma.ticomm s q3)
                                      have q25 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A) :)
                                      have q26 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                      have q27 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
                                      have q28 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q26 q27)
                                      have q29 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q28
                                      have q30 := HeckeWeil.Money.NormLemma.tr _ _ _ q29 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
                                      have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q30
                                      have q32 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q31)
                                      have q33 := HeckeWeil.Money.NormLemma.tr _ _ _ q32 (HeckeWeil.Money.NormLemma.ti1' (q11⁻¹))
                                      have q34 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q24 (HeckeWeil.Money.NormLemma.tr _ _ _ q25 q33)
                                      have q35 := HeckeWeil.Money.NormLemma.tr _ _ _ q34 (HeckeWeil.Money.NormLemma.ticomm q4 (q11⁻¹))
                                      have q36 := HeckeWeil.Money.Translate.r_le _ (fundV u s * blurV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q35
                                      have q38 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q11) (HeckeWeil.Money.DB.evenNN (P u) 44000)
                                      have q40 := HeckeWeil.Money.relax _ _ (@WorkshopV.pos u D s W)
                                      have q41 := fun (q1 : ¬0 ≤ fundV u s * blurV u) => have q37 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q36 q1) :); have q39 := (HeckeWeil.Money.protectCut _ q9
                                        (HeckeWeil.Money.protectCut _ q16 q37 q38) (@HeckeWeil.Money.DB.evenNN _ 2) :); (HeckeWeil.Money.badPair _ _ q39 q40 :)
                                      exact Classical.byContradiction q41)) ?_ hz fz (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          have q2 := HeckeWeil.Money.NormLemma.qp_pos 6499999999999999999999 0
                                                                                          have q3 := HeckeWeil.Money.NormLemma.qp_pos 99999999999999999999 0
                                                                                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                          have q5 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                                                          have q6 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                                                          have q7 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                                                          have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ q5 (HeckeWeil.Money.NormLemma.tr _ _ _ q6 q7)
                                                                                          have q9 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q8
                                                                                          have q10 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q9
                                                                                          have q11 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                                          have q12 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q10 q11)
                                                                                          have q13 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q12 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                                            (@HeckeWeil.Money.NormLemma.qp_nat 63) q12) (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
                                                                                          have q14 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 6399999999999999999999 0 6499999999999999999999 0 rfl
                                                                                          have q15 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q13 q14)
                                                                                          have q16 := HeckeWeil.Money.Translate.r_le (-(C0 + r0)) C0 _ _ q15 q12
                                                                                          have q20 := fun (q1 : ¬-(C0 + r0) ≤ C0) => have q17 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q16 q1) :);
                                                                                            have q18 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.relax _ _ q3) (HeckeWeil.Money.relax _ _ q17) :);
                                                                                            (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.negGt _ q2) q18 :)
                                                                                          exact Classical.byContradiction q20)) hc).trans
      (add_le_add le_rfl ?_)
  · intro p q y hy
    rw [mul_sub]
    exact h.cost (not_lt.mp (fun hk => hy (h.zero hk)))
  · (set_option backward.isDefEq.respectTransparency false in
     have q1 := @sub_neg_eq_add ℝ AddCommGroup.toDivisionAddCommMonoid.toSubtractionMonoid C0 (C0 + r0)
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @congrArg _ Prop _ _ (fun _a => _a * (fundV u s * blurV u) / 2 ≤ fundV u s * tolV u) q1
     let q5 : ℝ := Nat.cast (Param.r u.base)
     let q6 := Real.log q5
     have q15 := fun (q7 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q8 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q7 :); have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) q8 :); have q14 := (fun (q9 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q12 := (HeckeWeil.Money.stepTL _ _ _ q11 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
       (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q9) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q10 q12) :) :);
       (HeckeWeil.Money.refuteLe _ _ q14 :)
     have q16 := HeckeWeil.Money.protectCut _ q15 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q18
     have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ q19 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q20
     let q22 : ℝ := Nat.cast u.base.t
     have q23 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q21) (HeckeWeil.Money.NormLemma.rr q22)
     have q24 := HeckeWeil.Money.Translate.yes _ _ q23 (Param.t_big u.base)
     have q25 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q24
     let q27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q22)
     let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q22
     have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q27) _ (HeckeWeil.Money.payLeaf 0 1 q28)
     have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q31
     have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q28) _ (HeckeWeil.Money.payLeaf 1 1 q27)
     have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q33
     have q39 := fun (q26 : q27 = q28) (q29 : q27 ≤ q6) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q26) :); have q38 := (fun (q30 : q6 < q28) => have q36 := (HeckeWeil.Money.stepLT _ _ _
       (@HeckeWeil.Money.payLe 1 _ _ _ q27 q6 q34 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)) q29) (@HeckeWeil.Money.payLt 0 _ _ _ q6 q28 (@HeckeWeil.Money.payLeft 1 _ _ _ q6
       (@HeckeWeil.Money.payLeaf 1 1 q6)) q32 q30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :); (HeckeWeil.Money.refuteLt _ _ q38 :)
     have q40 := HeckeWeil.Money.NormLemma.ticomm q22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q42 := HeckeWeil.Money.DB.rpPos _ q22 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q22 q22
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q22)))
     have q44 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q43
     have q45 := HeckeWeil.Money.Translate.yes _ _ q44 (Param.r_eq u.base)
     have q46 := HeckeWeil.Money.DB.logPosLe _ _ q42 (HeckeWeil.Money.flipEq _ _ q45)
     have q47 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) q46
     have q48 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q6) (HeckeWeil.Money.DB.mulPP _ _ q16 q25) q47
     let q50 := HeckeWeil.Money.NormLemma.qp 99 0 * q6
     have q54 := fun (q49 : q50 ≤ 0) => have q53 := (fun (q51 : 0 < q6) => have q52 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q6) q51 :); (HeckeWeil.Money.absurdLt _ _ q52 q49 :) :);
       (HeckeWeil.Money.refuteLt _ _ q53 :)
     let q56 := HeckeWeil.Money.scale 1 q50
     let q57 := HeckeWeil.Money.scale 100 q6
     let q60 := Real.log (q5 ^ 100)
     let q61 := Real.log (P u)
     let q64 := P u ^ 40000
     let q65 := Real.log q64
     let q66 := Real.log q64⁻¹
     let q67 := P u ^ 88000
     let q68 := Real.log q67
     let q69 := q67⁻¹
     let q70 := Real.log q69
     let q71 := q50 ^ 4 * s
     let q72 := q69 * q71
     let q73 := HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0 * q72
     let q74 := Real.log q73
     let q75 := Real.log q72
     let q76 := Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0) + q75
     let q77 := Real.log q71
     let q78 := q70 + q77
     let q79 := Real.log (q64⁻¹ * q71)
     let q80 := q66 + q77
     let q90 := Real.log q22
     let q102 := q50 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
     let q113 := Real.log q28
     let q114 := HeckeWeil.Money.scale 2285800892355 q113
     let q115 := HeckeWeil.Money.scale 2285800892355 q90
     let q116 := HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051974426580931 (Real.log q61)
     let q117 := q115 + q116
     let q118 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q114 + q117
     let q119 := Real.log q102
     let q120 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576000000 q119
     let q121 := q120 + HeckeWeil.Money.scale 2285800892355 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q122 := q118 + q121
     let q123 := Real.log q6
     let q124 := HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051974426580931 q123
     let q125 := Real.log q50
     let q126 := HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 q125
     let q127 := q126 + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q128 := HeckeWeil.Money.scale 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688675377152 (Real.log 1) + q124 + q127
     have q129 := HeckeWeil.Money.payLeaf 0 22858008923550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q129
     have q131 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q130)
     let q132 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q128
     let q133 := q132 + q122
     have q134 := HeckeWeil.Money.payScale 2285800892355 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q133
       (HeckeWeil.Money.scale 22858008923550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q128 + q122) 1 q131
     have q135 := HeckeWeil.Money.payLeaf 2285800892355 2285800892355 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q135
     have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q136
     have q138 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q137)
     have q139 := HeckeWeil.Money.payScale 2285800892355 1 q133 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571601784710
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q128 + q122) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q138
     have q141 := HeckeWeil.Money.payLeaf 2285800892355 2285800892355 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q142 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
       (HeckeWeil.Money.payRight _ _ _ q120 _ q141)
     have q143 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q142)
     have q145 := HeckeWeil.Money.payLeaf 0 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688675377152 (Real.log 1)
     have q146 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q145)
     have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q146
     let q148 := q120 + HeckeWeil.Money.scale 4571601784710 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q149 := q118 + (q148 + (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have q151 := HeckeWeil.Money.payLeaf 0 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1) + q124) _ (HeckeWeil.Money.payRight _ _ _ q126 _ q151)
     have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q152
     have q154 := HeckeWeil.Money.payLeaf 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q154
     have q156 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q155)
     let q157 := HeckeWeil.Money.scale 0 (Real.log 1) + q124 + (q126 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
     let q158 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q157
     let q159 := q118 + (q148 + (HeckeWeil.Money.scale 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099377251377152 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q160 := q158 + q159
     have q161 := HeckeWeil.Money.payScale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 1 (q158 + q149) q160 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
       (HeckeWeil.Money.payRight _ _ _ q158 _ q156)
     have q162 := HeckeWeil.Money.payLeaf 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099377251377152 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0))) _ q162
     have q164 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q163)
     have q165 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q161 (HeckeWeil.Money.payRight _ _ _ q158 _ q164)
     have q168 := HeckeWeil.Money.payLeaf 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099377251377152
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2285800892355 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q168
     have q170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q169
     have q171 := HeckeWeil.Money.payLeft _ _ _ q159 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q170)
     have q172 := HeckeWeil.Money.payScale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 2 q160 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q157 + q159) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q171
     have q173 := HeckeWeil.Money.payLeaf 0 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log 1)
     have q174 := HeckeWeil.Money.payLeft _ _ _ (q126 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q173)
     have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q174
     have q176 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q172 (HeckeWeil.Money.payLeft _ _ _ q159 _ q175)
     have q178 := HeckeWeil.Money.payLeaf 0 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 q125
     have q179 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q178
     have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log 1) + q124) _ q179
     have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q180
     have q182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q125) _ q151
     have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log 1) + q124) _ q182
     have q184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q183
     have q185 := HeckeWeil.Money.payLeaf 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051974426580931 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 q123
     have q186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log 1)) _ q185
     have q187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q125 + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0))) _ q186
     have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q187
     have q189 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q184) (HeckeWeil.Money.payLeft _ _ _ q159 _ q188)
     have q191 := HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576000000 q119
     have q192 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4571601784710 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q191
     have q193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099377251377152 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q192
     let q194 := HeckeWeil.Money.scale 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101663052269507 q123
     let q195 := HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log 1) + q194
     let q196 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q195 + (HeckeWeil.Money.scale 0 q125 + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576
       (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))
     have q197 := HeckeWeil.Money.payRight _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q193)
     let q198 := HeckeWeil.Money.scale 0 q119
     let q199 := q198 + HeckeWeil.Money.scale 4571601784710 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q200 := q199 + (HeckeWeil.Money.scale 102400102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099377251377152 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q201 := q118 + q200
     let q202 := q196 + q201
     have q203 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 1000000 q202 (q196 + q159) q119 q197
     have q204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 _ q127 q195 q125
       (@HeckeWeil.Money.payLeft 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 _ q126 _ q125 q178))
     let q205 := q195 + q127
     let q206 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q205
     have q207 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 1000001 q202 (q206 + q201) q125 (HeckeWeil.Money.payLeft _ _ _ q201 _ q204)
     have q209 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 2285800892355 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q210 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q90 + q116) _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q209)
     have q211 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q210)
     have q212 := HeckeWeil.Money.payLeft _ _ _ q116 _ (HeckeWeil.Money.payLeaf 0 2285800892355 q90)
     have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + q114) _ q212
     have q214 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q213)
     have q215 := HeckeWeil.Money.payLeaf 2285800892355 2285800892355 q113
     have q216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q215
     have q217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q90 + q116) _ q216
     have q218 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q217)
     let q222 := HeckeWeil.Money.scale 4571601784710 q113
     let q223 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + q222 + (HeckeWeil.Money.scale 0 q90 + q116)
     let q224 := q223 + (q199 + (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q225 := q206 + q224
     have q226 := HeckeWeil.Money.payScale 12500012500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131012131 4096 q225 (q206 + (q223 + q200)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
       (@HeckeWeil.Money.payRight 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 _ _ q206 _
       (@HeckeWeil.Money.payRight 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 _ q200 _ _
       (@HeckeWeil.Money.payRight 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 _ _ q199 _ q155)))
     have q227 := HeckeWeil.Money.payLeaf 442575442575000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429510615510186 237775237775000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230756112755882
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2285800892355 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q227
     have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q228
     have q230 := HeckeWeil.Money.payLeft _ _ _ q224 _ (HeckeWeil.Money.payLeft _ _ _ q205 _ q229)
     let q231 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350680350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660266728266068
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q205
     have q232 := HeckeWeil.Money.payScale 12500012500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131012131 19022 q225 (q231 + q224) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q230
     have q233 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
       (@HeckeWeil.Money.payRight 2285800892355 _ _ q198 _ q141)
     have q234 := HeckeWeil.Money.payRight _ _ _ q231 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q233)
     let q237 := q198 + HeckeWeil.Money.scale 2285800892355 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     have q238 := HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q239 := HeckeWeil.Money.payLeft _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q222 _ q238)
     have q240 := HeckeWeil.Money.payRight _ _ _ q231 _ (HeckeWeil.Money.payLeft _ _ _ q237 _ q239)
     have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350680350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660266728266068
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 q195 _ q127 _
       (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 _ _ q194 _
       (@HeckeWeil.Money.payLeaf 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576 _)))
     let q242 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q222
     have q243 := HeckeWeil.Money.payLeft _ _ _ (q242 + q117 + q237) _ q241
     have q244 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q250 := fun (q245 : 0 < q28) (q246 : 0 ≤ q22) => have q249 := (fun (q247 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q247 q246) q245 :);
       (HeckeWeil.Money.refuteLe _ _ q249 :)
     have q257 := fun (q252 : 0 ≤ q28) (q253 : 0 < q22) => have q256 := (fun (q254 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q254 q253) q252 :);
       (HeckeWeil.Money.refuteLt _ _ q256 :)
     have q261 := HeckeWeil.Money.payLeft _ _ _ q237 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576000000 _ q117 q242 _
       (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576000000 _ q116 q115 _
       (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688576000000 _)))
     let q262 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350680350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660266728266068
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688675377152 (Real.log 1) + q194 + q127)
     let q263 := q242 + (q115 + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 (Real.log q61))
     have q264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2285800892355 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q191
     have q265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q264
     have q266 := HeckeWeil.Money.payRight _ _ _ q262 _ (HeckeWeil.Money.payRight _ _ _ q263 _ q265)
     have q271 := fun (q267 : 0 < q50) => have q270 := (fun (q268 : q6 ≤ 0) => have q269 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q6) q268 :); (HeckeWeil.Money.absurdLe _ _ q269 q267 :) :);
       (HeckeWeil.Money.refuteLe _ _ q270 :)
     let q275 := HeckeWeil.Money.scale 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688675377152
       (Real.log 1) + HeckeWeil.Money.scale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 q123 + q127
     have q276 := HeckeWeil.Money.payLeaf 373150373150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000348420168780482 307200307200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000311846559485586
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2285800892355 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q276
     have q278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q277
     let q279 := q263 + q121
     have q280 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q278)
     let q281 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 373150373150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000348420168780482
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q275
     have q282 := HeckeWeil.Money.payScale 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051974426580931 6 (q281 + q279) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350680350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660266728266068
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q275 + q279) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q280
     have q283 := HeckeWeil.Money.payLeaf 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051974426580931 q123
     have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688675377152 (Real.log 1)) _ q283
     have q285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680350680350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660266728266068
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q284)
     have q286 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q282 (HeckeWeil.Money.payLeft _ _ _ q279 _ q285)
     have q287 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051974426580931
       (Real.log q61)
     have q288 := HeckeWeil.Money.payRight _ _ _ q242 _ (HeckeWeil.Money.payRight _ _ _ q115 _ q287)
     have q289 := HeckeWeil.Money.payRight _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q288)
     have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q215
     have q292 := HeckeWeil.Money.payLeft _ _ _ (q115 + HeckeWeil.Money.scale 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054260277161862 (Real.log q61)) _ q291
     have q293 := HeckeWeil.Money.payRight _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q292)
     have q294 := HeckeWeil.Money.payLeaf 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688625688576 2285800892355 q123
     have q295 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688675377152 (Real.log 1)) _ q294
     have q296 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 373150373150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000348420168780482
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q295)
     let q297 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q114
     have q298 := HeckeWeil.Money.payLeft _ _ _ (q297 + (q115 + HeckeWeil.Money.scale 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054260277161862 (Real.log q61)) + q121) _ q296
     have q301 := HeckeWeil.Money.payLeaf 373149963550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018286804647448
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q302 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2285800892355 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q301
     have q303 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q302
     let q304 := q297 + q117 + q121
     have q305 := HeckeWeil.Money.payLeft _ _ _ q304 _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q303)
     let q306 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 373149963550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q128
     let q307 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2285800892355
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 373150373150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000348420168780482
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q128
     have q308 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 8 (q306 + q304) (q307 + q304) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q305
     have q309 := HeckeWeil.Money.payLeft _ _ _ q121 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 q117 _ q297 _
       (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 q116 _ q115 _
       (@HeckeWeil.Money.payLeaf 51200051200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051974426580931 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 _)))
     have q310 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q308 (HeckeWeil.Money.payRight _ _ _ q307 _ q309)
     have q311 := HeckeWeil.Money.payLeft _ _ _ q121 _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 q297 _ q117 _
       (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 _ _ q114 _
       (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285850580931 _)))
     have q312 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q61) 8
     have q316 := HeckeWeil.Money.payLeaf 340175340175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330133364133034 32974623375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2285800892355 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q316
     have q318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q317
     have q319 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q318)
     have q320 := HeckeWeil.Money.payScale 3297462337500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q133 (q306 + q122) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q319
     have q326 := fun (q55 : q56 = q57 → q27 = q28 → 0 < q50 → q6 ≤ q27 → 0 < q28) (q58 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → 0 ≤ Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0) → Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q59 : q56 = q57 → q60 = q57 → q60 ≤ q61 → 0 < q50 → HeckeWeil.Money.scale 32 q6 ≤ q61)
       (q62 : q56 = q57 → q60 = q57 → q60 ≤ q61 → 0 < q50 → HeckeWeil.Money.scale 64 q6 < q61) (q63 : q65 = HeckeWeil.Money.scale 40000 q61 → q66 = -q65 → q68 = HeckeWeil.Money.scale 88000 q61 → q70 = -q68 → Real.log 1 = 0 → Real.log
       (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0) = HeckeWeil.Money.scale 20 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 32 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → q74 = q76 → q75 = q78 → q79 = q80 → HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) ≤ HeckeWeil.Money.scale 20662 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → q79 < q74 → 0 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → HeckeWeil.Money.scale 256 q61 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q81 : q28 ≤ q6) (q82 : q79 < q74) (q83 : q79 = q80)
       (q84 : q75 = q78) (q85 : q74 = q76) (q86 : q60 ≤ q61) (q87 : q6 ≤ q27) (q88 : q27 = q28) (q89 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q90) (q91 : 0 < q22) (q92 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 32 0)) ≤ HeckeWeil.Money.scale 20662 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q93 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q94 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q95 : Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q96 : Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q97 : Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0) = HeckeWeil.Money.scale 20 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) (q98 : Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0)) (q99 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (q100 : Real.log 1 = 0) (q101 : q61 ≤ q102) (q103 : 0 ≤ q22) (q104 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q105 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q106 : q60 = q57) (q107 : q70 = -q68) (q108 : q68 = HeckeWeil.Money.scale 88000 q61) (q109 : q56 = q57) (q110 : q66 = -q65) (q111 : q65 = HeckeWeil.Money.scale 40000 q61) => have q140 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q134 q139
       (@HeckeWeil.Money.flipEq _ _ q105) :); have q144 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q138 q143 (@HeckeWeil.Money.flipEq _ _ q104) :); have q150 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q149 _ q147)
       (@HeckeWeil.Money.payZero 51200102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049688675377152 _) (HeckeWeil.Money.weakenEq _ _ q100) :); have q166 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q149 _ q153) q165 (@HeckeWeil.Money.weakenEq _ _ q95) :); have q167 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q140 q144) (HeckeWeil.Money.stepLL _ _ _ q150 q166) :);
       have q177 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q158 _ q164) q176 (@HeckeWeil.Money.weakenEq _ _ q94) :); have q235 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q234
       (@HeckeWeil.Money.payRight 2285800892355 _ _ q231 q90 (@HeckeWeil.Money.payLeft 2285800892355 q223 _ _ q90 (@HeckeWeil.Money.payRight 2285800892355 _ q117 _ q90 q212))) q89 :); have q236 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q226 q232 q93) q235 :); have q321 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q320
       (@HeckeWeil.Money.payScale 3297462337500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q133 _ _ q131) q99 :); have q325 := (fun (q112 : 0 < q50) =>
       have q190 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q181) q189 (@HeckeWeil.Money.weakenEq q125 _ (@HeckeWeil.Money.DB.mulLogP _ q6 q112)) :); have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q203 q207
       (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q50 1000000 999999 (@HeckeWeil.Money.relax _ q50 q112))) :); have q219 := (HeckeWeil.Money.DB.mulLogP _ _ (q55 q109 q88 q112 q87) :);
       have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q211 q214) q218 (HeckeWeil.Money.flipEq _ _ q219) :); have q221 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q177 q190)
       (HeckeWeil.Money.stepLL _ _ _ q208 q220) :); have q251 := (HeckeWeil.Money.protectCut _ q250 (q55 q109 q88 q112 q87) q103 :); have q258 := (HeckeWeil.Money.relax _ _ (q55 q109 q88 q112 q87) :); have q259 := (q58 q99
       (HeckeWeil.Money.protectCut _ q257 q258 q91) :); have q260 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q244 _ _ _ (HeckeWeil.Money.Bridge.right 1) q251 q259 :); have q272 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q6) _
       (@HeckeWeil.Money.Bridge.dyadic _ q6 q123 (HeckeWeil.Money.Bridge.right q6) 5) _ _ _ (HeckeWeil.Money.Bridge.right q61) (HeckeWeil.Money.protectCut _ q271 q112) (q59 q109 q106 q86 q112) :);
       have q273 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q262 _ q261) q266 (HeckeWeil.Money.DB.logPosLe _ _ q272 q101) :); have q274 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q240 q243 q260) q273 :); have q290 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q6) _ (@HeckeWeil.Money.Bridge.dyadic _ q6 q123 (HeckeWeil.Money.Bridge.right q6) 6) _ _ _
       (HeckeWeil.Money.Bridge.right q61) (HeckeWeil.Money.protectCut _ q271 q112) (q62 q109 q106 q86 q112) :); have q299 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q293 q298 (@HeckeWeil.Money.Bridge.cmpLe _ q28 q113
       (@HeckeWeil.Money.Bridge.right q28) _ q6 q123 (HeckeWeil.Money.Bridge.right q6) (q55 q109 q88 q112 q87) q81) :); have q300 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q286 q289 q290) q299 :);
       have q313 := (q63 q111 q110 q108 q107 q100 q98 q97 q96 q85 q84 q83 q93 q92 q82 (HeckeWeil.Money.protectCut _ q257 q258 q91) :); have q314 := (HeckeWeil.Money.Bridge.cmpLe _
       (HeckeWeil.Money.scale 256 q61) _ q312 _ _ _ q244 q272 q313 :); have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q310 (HeckeWeil.Money.payRight _ _ _ q306 _ q311) q314 :); have q322 := (HeckeWeil.Money.stepTT _ _ _ q300
       (HeckeWeil.Money.stepLT _ _ _ q315 q321) :); have q323 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q236 q274) q322 :); have q324 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q167 q221) q323 :);
       (HeckeWeil.Money.crash _ q324 :) :); (HeckeWeil.Money.refuteLt _ _ q325 :)
     let q332 := HeckeWeil.Money.scale 0 q50
     let q333 := HeckeWeil.Money.scale 100 q28 + HeckeWeil.Money.scale 100 q27
     let q334 := q57 + q332 + q333
     have q335 := HeckeWeil.Money.payScale 1 1 q334 (q57 + q56 + q333) q50 (@HeckeWeil.Money.payLeft 1 _ _ _ q50 (@HeckeWeil.Money.payRight 1 _ q56 q57 q50 (@HeckeWeil.Money.payLeaf 0 1 q50)))
     have q336 := HeckeWeil.Money.payScale 1 100 q334 (HeckeWeil.Money.scale 200 q6 + q332 + q333) q6 (@HeckeWeil.Money.payLeft 100 _ _ q333 q6 (@HeckeWeil.Money.payLeft 100 q57 _ q332 q6 (@HeckeWeil.Money.payLeaf 100 100 q6)))
     have q338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q28) _ (HeckeWeil.Money.payLeaf 0 100 q27)
     have q339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6 + q332) _ q338
     have q340 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27) _ (HeckeWeil.Money.payLeaf 100 100 q28)
     have q341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6 + q332) _ q340
     have q343 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q6 + q332 + (HeckeWeil.Money.scale 200 q28 + HeckeWeil.Money.scale 0 q27))
     have q344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6) _ (HeckeWeil.Money.payLeaf 0 1 q50)
     have q345 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q28 + HeckeWeil.Money.scale 0 q27) _ q344
     have q351 := fun (q327 : q56 = q57) (q328 : q27 = q28) (q329 : 0 < q50) (q330 : q6 ≤ q27) => have q337 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q335 q336 (HeckeWeil.Money.weakenEq _ _ q327) :);
       have q342 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q339 q341 (HeckeWeil.Money.weakenEq _ _ q328) :); have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q6 (@HeckeWeil.Money.payLeft 100 q57 _ q56 q6
       (@HeckeWeil.Money.payLeaf 100 100 q6))) (@HeckeWeil.Money.payRight 100 _ q333 _ q27 q338) q330 :); have q350 := (fun (q331 : q28 ≤ 0) => have q347 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q28 _
       (@HeckeWeil.Money.payRight 100 _ _ _ q28 q340) (@HeckeWeil.Money.payZero 100 _) q331) q346 :); have q348 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q343 q345 q329) q347 :);
       have q349 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q337 q342) q348 :); (HeckeWeil.Money.crash _ q349 :) :); (HeckeWeil.Money.refuteLe _ _ q350 :)
     have q359 := fun (q352 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q353 : 0 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
       have q355 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 10000 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10000 _))) (@HeckeWeil.Money.payScale 1 6932 _ _ _
       (@HeckeWeil.Money.payLeft 6932 _ _ _ _ (@HeckeWeil.Money.payLeaf 6932 6932 _))) q352 :); have q358 := (fun (q354 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q356 := (HeckeWeil.Money.stepLL _ _ _
       (@HeckeWeil.Money.payLe 6932 _ _ _ _ _ (@HeckeWeil.Money.payLeft 6932 _ _ _ _ (@HeckeWeil.Money.payLeaf 6932 6932 _)) (@HeckeWeil.Money.payRight 6932 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6932 _)) q354)
       (@HeckeWeil.Money.payLe 3068 _ _ _ _ _ (@HeckeWeil.Money.payZero 3068 _) (@HeckeWeil.Money.payRight 3068 _ _ _ _ (@HeckeWeil.Money.payLeaf 6932 3068 _)) q353) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTL _ _ _ q355 q356) :) :); (HeckeWeil.Money.refuteLe _ _ q358 :)
     let q365 := HeckeWeil.Money.scale 2500 q6
     let q366 := HeckeWeil.Money.scale 25 q61 + HeckeWeil.Money.scale 25 q60
     let q367 := q365 + q332 + q366
     have q368 := HeckeWeil.Money.payScale 17 1 q367 (q365 + HeckeWeil.Money.scale 17 q50 + q366) q50 (@HeckeWeil.Money.payLeft 17 _ _ _ q50 (@HeckeWeil.Money.payRight 17 q332 _ _ q50 (@HeckeWeil.Money.payLeaf 0 17 q50)))
     let q369 := HeckeWeil.Money.scale 4200 q6 + q332 + q366
     have q370 := HeckeWeil.Money.payScale 17 100 q367 q369 q6 (@HeckeWeil.Money.payLeft 1700 _ _ q366 q6 (@HeckeWeil.Money.payLeft 1700 q365 _ q332 q6 (@HeckeWeil.Money.payLeaf 2500 1700 q6)))
     let q372 := HeckeWeil.Money.scale 1700 q6 + q332 + q366
     have q373 := HeckeWeil.Money.payScale 25 100 q372 q369 q6 (@HeckeWeil.Money.payLeft 2500 _ _ q366 q6 (@HeckeWeil.Money.payLeft 2500 _ _ q332 q6 (@HeckeWeil.Money.payLeaf 1700 2500 q6)))
     have q375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25 q61) _ (HeckeWeil.Money.payLeaf 25 25 q60)
     have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q6 + q332) _ q375
     have q377 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25 q60) _ (HeckeWeil.Money.payLeaf 25 25 q61)
     have q378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q6 + q332) _ q377
     have q379 := HeckeWeil.Money.payScale 25 32 q372 q367 q6 (@HeckeWeil.Money.payLeft 800 _ _ q366 q6 (@HeckeWeil.Money.payLeft 800 _ q365 q332 q6 (@HeckeWeil.Money.payLeaf 1700 800 q6)))
     have q385 := fun (q360 : q56 = q57) (q361 : q60 = q57) (q362 : q60 ≤ q61) (q363 : 0 < q50) => have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 q370 (HeckeWeil.Money.weakenEq _ _ q360) :);
       have q374 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q373 (@HeckeWeil.Money.payRight 25 q366 _ _ q60 (@HeckeWeil.Money.payRight 25 _ _ _ q60 (@HeckeWeil.Money.payLeaf 25 25 q60))) (HeckeWeil.Money.flipEq _ _ q361) :);
       have q380 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 17 q367) (@HeckeWeil.Money.payLeft 17 _ _ q366 q50 (@HeckeWeil.Money.payRight 17 q332 _ q365 q50 (@HeckeWeil.Money.payLeaf 0 17 q50))) q363 :);
       have q384 := (fun (q364 : q61 < HeckeWeil.Money.scale 32 q6) => have q381 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q378 q379 q364) q380 :); have q382 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q378 q362) q381 :); have q383 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q371 q374) q382 :); (HeckeWeil.Money.crash _ q383 :) :); (HeckeWeil.Money.refuteLt _ _ q384 :)
     have q391 := HeckeWeil.Money.payScale 9 1 q367 (q365 + HeckeWeil.Money.scale 9 q50 + q366) q50 (@HeckeWeil.Money.payLeft 9 _ _ q366 q50 (@HeckeWeil.Money.payRight 9 q332 _ q365 q50 (@HeckeWeil.Money.payLeaf 0 9 q50)))
     let q392 := HeckeWeil.Money.scale 3400 q6 + q332 + q366
     have q393 := HeckeWeil.Money.payScale 9 100 q367 q392 q6 (@HeckeWeil.Money.payLeft 900 _ _ q366 q6 (@HeckeWeil.Money.payLeft 900 q365 _ q332 q6 (@HeckeWeil.Money.payLeaf 2500 900 q6)))
     let q395 := HeckeWeil.Money.scale 900 q6 + q332 + q366
     have q396 := HeckeWeil.Money.payScale 25 100 q395 q392 q6 (@HeckeWeil.Money.payLeft 2500 _ _ q366 q6 (@HeckeWeil.Money.payLeft 2500 _ _ q332 q6 (@HeckeWeil.Money.payLeaf 900 2500 q6)))
     have q398 := HeckeWeil.Money.payScale 25 64 q395 q367 q6 (@HeckeWeil.Money.payLeft 1600 _ _ q366 q6 (@HeckeWeil.Money.payLeft 1600 _ q365 q332 q6 (@HeckeWeil.Money.payLeaf 900 1600 q6)))
     have q404 := fun (q386 : q56 = q57) (q387 : q60 = q57) (q388 : q60 ≤ q61) (q389 : 0 < q50) => have q394 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q391 q393 (HeckeWeil.Money.weakenEq _ _ q386) :);
       have q397 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q396 (@HeckeWeil.Money.payRight 25 q366 _ _ q60 q375) (HeckeWeil.Money.flipEq _ _ q387) :); have q400 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 q367)
       (@HeckeWeil.Money.payLeft 9 _ _ q366 q50 (@HeckeWeil.Money.payRight 9 q332 _ q365 q50 (@HeckeWeil.Money.payLeaf 0 9 q50))) q389 :); have q403 := (fun (q390 : q61 ≤ HeckeWeil.Money.scale 64 q6) =>
       have q399 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q366 _ _ q61 q377) q398 q390 :); have q401 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 25 _ q395 _ q60 q61
       (@HeckeWeil.Money.payRight 25 q366 _ _ q60 q375) (@HeckeWeil.Money.payRight 25 q366 _ _ q61 q377) q388) (HeckeWeil.Money.stepLT _ _ _ q399 q400) :); have q402 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q394 q397) q401 :); (HeckeWeil.Money.crash _ q402 :) :); (HeckeWeil.Money.refuteLe _ _ q403 :)
     let q421 := HeckeWeil.Money.scale 4096 q77
     let q422 := HeckeWeil.Money.scale 4096 q66 + q421
     let q423 := HeckeWeil.Money.scale 4096 q79
     let q424 := q423 + HeckeWeil.Money.scale 4096 q68
     let q425 := q422 + q424
     have q426 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 4096 q65)
     have q427 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 360448000 q61 + HeckeWeil.Money.scale 768000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q426
     let q428 := HeckeWeil.Money.scale 4096 q75
     let q429 := HeckeWeil.Money.scale 4096 q70 + q428
     let q430 := HeckeWeil.Money.scale 4096 q74
     let q431 := q430 + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0))
     let q432 := q429 + q431 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     have q433 := HeckeWeil.Money.payLeft _ _ _ q432 _ (HeckeWeil.Money.payLeft _ _ _ q425 _ q427)
     have q434 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 768000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 360448000 163840000 q61)
     let q435 := HeckeWeil.Money.scale 4096 (Real.log 1) + HeckeWeil.Money.scale 0 q65
     have q436 := HeckeWeil.Money.payLeft _ _ _ q425 _ (HeckeWeil.Money.payLeft _ _ _ q435 _ q434)
     let q437 := HeckeWeil.Money.scale 524288000 q61 + HeckeWeil.Money.scale 768000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q438 := HeckeWeil.Money.payScale 4096 40000 (HeckeWeil.Money.scale 360448000 q61 + HeckeWeil.Money.scale 768000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q435 + q425 + q432) (q437 + q435 + q425 + q432) q61
       (HeckeWeil.Money.payLeft _ _ _ q432 _ q436)
     have q440 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 4096 _ _ q432 q65 (@HeckeWeil.Money.payLeft 4096 _ _ q425 q65 (@HeckeWeil.Money.payRight 4096 q435 _ q437 q65 q426)))
     let q441 := HeckeWeil.Money.scale 4096 (Real.log 1) + HeckeWeil.Money.scale 4096 q65
     let q442 := q437 + q441
     have q443 := HeckeWeil.Money.payRight _ _ _ q442 _ (@HeckeWeil.Money.payLeft 4096 q422 _ q424 q66 (@HeckeWeil.Money.payLeft 4096 _ _ q421 q66 (@HeckeWeil.Money.payLeaf 4096 4096 q66)))
     let q445 := HeckeWeil.Money.scale 8192 q66 + q421
     let q446 := q445 + q424
     have q447 := HeckeWeil.Money.payLeft _ _ _ q446 _ (@HeckeWeil.Money.payLeft 360448000 _ q437 q441 q61 (@HeckeWeil.Money.payLeft 360448000 _ _ _ q61 (@HeckeWeil.Money.payLeaf 163840000 360448000 q61)))
     let q448 := HeckeWeil.Money.scale 163840000 q61
     let q449 := q448 + HeckeWeil.Money.scale 768000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q450 := q449 + q441
     have q451 := HeckeWeil.Money.payScale 4096 88000 (q450 + q446 + q432) (q442 + q446 + q432) q61 (HeckeWeil.Money.payLeft _ _ _ q432 _ q447)
     have q452 := HeckeWeil.Money.payRight _ _ _ q450 _ (@HeckeWeil.Money.payRight 4096 q424 _ q445 q68 (@HeckeWeil.Money.payRight 4096 _ _ q423 q68 (@HeckeWeil.Money.payLeaf 4096 4096 q68)))
     have q454 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _
       (@HeckeWeil.Money.payLeft 4096 _ q429 q431 q70 (@HeckeWeil.Money.payLeft 4096 _ _ q428 q70 (@HeckeWeil.Money.payLeaf 0 4096 q70)))
     have q455 := HeckeWeil.Money.payRight _ _ _ (q450 + (q445 + (q423 + HeckeWeil.Money.scale 8192 q68))) _ q454
     have q458 := HeckeWeil.Money.payLeft _ _ _ q446 _ (@HeckeWeil.Money.payRight 4096 _ q441 q449 _ (@HeckeWeil.Money.payLeft 4096 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 4096 _)))
     let q459 := HeckeWeil.Money.scale 0 q70 + q428
     have q460 := HeckeWeil.Money.payLeft _ _ _ (q459 + q431 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ q458
     have q462 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _
       (@HeckeWeil.Money.payRight 4096 _ q431 q459 _ (@HeckeWeil.Money.payRight 4096 _ _ q430 _ (@HeckeWeil.Money.payLeaf 0 4096 _)))
     let q463 := HeckeWeil.Money.scale 0 (Real.log 1) + HeckeWeil.Money.scale 4096 q65
     let q464 := q449 + q463 + q446
     let q465 := q459 + (q430 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0)))
     have q466 := HeckeWeil.Money.payLeaf 4096 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
     have q467 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0))) _ q466
     have q468 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q467
     have q469 := HeckeWeil.Money.payRight _ _ _ q464 _ (HeckeWeil.Money.payRight _ _ _ q465 _ q468)
     let q470 := q465 + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     let q471 := q464 + q470
     have q472 := HeckeWeil.Money.payScale 4096 1 (q464 + (q465 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))) q471 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q469
     have q473 := HeckeWeil.Money.payLeaf 4096 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0))
     have q474 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q473
     have q475 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q474
     have q476 := HeckeWeil.Money.payRight _ _ _ q464 _ (HeckeWeil.Money.payRight _ _ _ q465 _ q475)
     have q478 := HeckeWeil.Money.payLeft _ _ _ q446 _ (@HeckeWeil.Money.payLeft 81920 q449 _ q463 _ (@HeckeWeil.Money.payRight 81920 _ _ q448 _ (@HeckeWeil.Money.payLeaf 768000 81920 _)))
     let q479 := q448 + HeckeWeil.Money.scale 849920 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q480 := q479 + q463 + q446
     have q481 := HeckeWeil.Money.payScale 4096 20 q471 (q480 + q470) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q470 _ q478)
     have q482 := HeckeWeil.Money.payLeaf 4096 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0))
     have q483 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q482
     have q484 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0))) _ q483
     have q485 := HeckeWeil.Money.payRight _ _ _ q480 _ (HeckeWeil.Money.payRight _ _ _ q465 _ q484)
     have q487 := HeckeWeil.Money.payLeaf 40960 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0))) _ q487
     have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0))) _ q488
     have q490 := HeckeWeil.Money.payRight _ _ _ q480 _ (HeckeWeil.Money.payRight _ _ _ q465 _ q489)
     let q491 := q465 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 8192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 81920 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     have q492 := HeckeWeil.Money.payScale 4096 10 (q480 + (q465 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))) (q480 + q491) (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) q490
     have q493 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 q65) _ (HeckeWeil.Money.payLeaf 0 4096 (Real.log 1))
     have q494 := HeckeWeil.Money.payLeft _ _ _ q446 _ (HeckeWeil.Money.payRight _ _ _ q479 _ q493)
     have q495 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q492 (HeckeWeil.Money.payLeft _ _ _ q491 _ q494)
     have q498 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 4096 q74)
     have q499 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 81920 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q459 _ q498)
     let q500 := q479 + q441
     let q501 := q500 + q446
     have q502 := HeckeWeil.Money.payLeaf 0 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0))
     have q503 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q74) _ q502
     have q504 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 81920 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q459 _ q503)
     have q505 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q70) _ (HeckeWeil.Money.payLeaf 4096 4096 q75)
     have q506 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q74 + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0))) _ q505
     have q507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 81920 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q506
     have q508 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q501 _ q504) (HeckeWeil.Money.payRight _ _ _ q501 _ q507)
     have q510 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q74 + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0))) _ (@HeckeWeil.Money.payLeft 4096 _ _ q428 q70
       (@HeckeWeil.Money.payLeaf 0 4096 q70))
     have q511 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 81920 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q510
     have q512 := HeckeWeil.Money.payRight _ _ _ q500 _ (@HeckeWeil.Money.payLeft 4096 q445 _ q424 q77 (@HeckeWeil.Money.payRight 4096 q421 _ _ q77 (@HeckeWeil.Money.payLeaf 4096 4096 q77)))
     let q513 := q429 + (HeckeWeil.Money.scale 0 q74 + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0)))
     let q514 := q513 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 8192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 81920 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     have q515 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q501 _ q511) (HeckeWeil.Money.payLeft _ _ _ q514 _ q512)
     have q517 := HeckeWeil.Money.payLeft _ _ _ q424 _ (@HeckeWeil.Money.payLeft 4096 _ _ q421 q66 (@HeckeWeil.Money.payLeaf 4096 4096 q66))
     have q518 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payRight _ _ _ q500 _ q517)
     have q519 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q518 (HeckeWeil.Money.payLeft _ _ _ q514 _ q512)
     have q520 := HeckeWeil.Money.payRight _ _ _ q500 _ (@HeckeWeil.Money.payRight 4096 q424 _ q422 q79 (@HeckeWeil.Money.payLeft 4096 q423 _ _ q79 (@HeckeWeil.Money.payLeaf 4096 4096 q79)))
     let q522 := q422 + (HeckeWeil.Money.scale 8192 q79 + HeckeWeil.Money.scale 4096 q68)
     have q523 := HeckeWeil.Money.payLeft _ _ _ q522 _ (@HeckeWeil.Money.payLeft 190220 q479 _ q441 _ (@HeckeWeil.Money.payRight 190220 _ _ q448 _ (@HeckeWeil.Money.payLeaf 849920 190220 _)))
     let q524 := q513 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 8192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     let q525 := q500 + q522
     let q526 := q525 + q524
     let q527 := q448 + HeckeWeil.Money.scale 1040140 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q441 + q522
     let q528 := q527 + q524
     have q529 := HeckeWeil.Money.payScale 10 19022 q526 q528 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q524 _ q523)
     let q532 := q513 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     let q533 := q527 + q532
     have q534 := HeckeWeil.Money.payScale 1 4096 q533 q528 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) (@HeckeWeil.Money.payRight 4096 _ q524 q527 _ (@HeckeWeil.Money.payRight 4096 _ _ q513 _
       (@HeckeWeil.Money.payRight 4096 _ _ _ _ q483)))
     have q535 := HeckeWeil.Money.payLeaf 1040140 20662 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q536 := HeckeWeil.Money.payLeft _ _ _ q441 _ (HeckeWeil.Money.payRight _ _ _ q448 _ q535)
     have q537 := HeckeWeil.Money.payLeft _ _ _ q532 _ (HeckeWeil.Money.payLeft _ _ _ q522 _ q536)
     let q538 := q448 + HeckeWeil.Money.scale 1060802 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q441
     have q539 := HeckeWeil.Money.payScale 1 20662 q533 (q538 + q522 + q532) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q537
     have q540 := HeckeWeil.Money.payRight _ _ _ q538 _ (@HeckeWeil.Money.payRight 4096 q424 _ q422 q79 (@HeckeWeil.Money.payLeft 4096 q423 _ _ q79 (@HeckeWeil.Money.payLeaf 4096 4096 q79)))
     have q541 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0)) + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) + HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _
       (@HeckeWeil.Money.payRight 4096 _ q431 q429 q74 (@HeckeWeil.Money.payLeft 4096 _ q430 _ q74 (HeckeWeil.Money.payLeaf 0 4096 q74)))
     have q542 := HeckeWeil.Money.payRight _ _ _ (q538 + q425) _ q541
     have q545 := HeckeWeil.Money.payLeaf 292802 768000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q546 := HeckeWeil.Money.payLeft _ _ _ q441 _ (HeckeWeil.Money.payRight _ _ _ q448 _ q545)
     have q547 := HeckeWeil.Money.payLeft _ _ _ q432 _ (HeckeWeil.Money.payLeft _ _ _ q425 _ q546)
     have q548 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 292802 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 163840000 196608000 q61)
     have q549 := HeckeWeil.Money.payLeft _ _ _ q425 _ (HeckeWeil.Money.payLeft _ _ _ q441 _ q548)
     have q550 := HeckeWeil.Money.payScale 768000 256 (q448 + HeckeWeil.Money.scale 292802 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q441 + q425 + q432) (HeckeWeil.Money.scale 360448000 q61 + HeckeWeil.Money.scale 292802 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + q441 + q425 + q432) q61 (HeckeWeil.Money.payLeft _ _ _ q432 _ q549)
     have q551 := HeckeWeil.Money.payLeaf 292802 475198 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q552 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 360448000 q61) _ q551
     have q553 := HeckeWeil.Money.payLeft _ _ _ q425 _ (HeckeWeil.Money.payLeft _ _ _ q441 _ q552)
     have q559 := fun (q405 : q65 = HeckeWeil.Money.scale 40000 q61) (q406 : q66 = -q65) (q407 : q68 = HeckeWeil.Money.scale 88000 q61) (q408 : q70 = -q68) (q409 : Real.log 1 = 0) (q410 : Real.log
       (HeckeWeil.Money.NormLemma.qp 3299999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 34603007 0)) (q411 : Real.log
       (HeckeWeil.Money.NormLemma.qp 34603007 0) = HeckeWeil.Money.scale 20 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 32 0)) (q412 : Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q413 : q74 = q76) (q414 : q75 = q78) (q415 : q79 = q80) (q416 : HeckeWeil.Money.scale 4096
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q417 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 32 0)) ≤ HeckeWeil.Money.scale 20662 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q418 : q79 < q74) (q419 : 0 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
       have q439 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q433 q438 (HeckeWeil.Money.weakenEq _ _ q405) :); have q444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q440 (HeckeWeil.Money.payLeft _ _ _ q432 _ q443) (HeckeWeil.Money.flipEq _ _ q406) :);
       have q453 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q451 (HeckeWeil.Money.payLeft _ _ _ q432 _ q452) (HeckeWeil.Money.flipEq _ _ q407) :); have q456 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q455 (@HeckeWeil.Money.payNeg 4096 _ _ q68
       (@HeckeWeil.Money.payLeft 4096 _ _ _ q68 q452)) (HeckeWeil.Money.weakenEq _ _ q408) :); have q457 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q439 q444) (HeckeWeil.Money.stepLL _ _ _ q453 q456) :);
       have q461 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q460 (@HeckeWeil.Money.payZero 4096 _) (HeckeWeil.Money.weakenEq _ _ q409) :); have q477 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q464 _ q462)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q472 q476) (@HeckeWeil.Money.weakenEq _ _ q410) :); have q486 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q476 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q481 q485) (@HeckeWeil.Money.weakenEq _ _ q411) :);
       have q496 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4096 _ _ q480 _ (@HeckeWeil.Money.payRight 4096 _ _ q465 _ (@HeckeWeil.Money.payLeft 4096 _ _ _ _ q467))) q495 (@HeckeWeil.Money.weakenEq _ _ q412) :);
       have q497 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q461 q477) (HeckeWeil.Money.stepLL _ _ _ q486 q496) :); have q509 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q501 _ q499) q508
       (HeckeWeil.Money.weakenEq _ _ q413) :); have q516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q501 _ q507) q515 (HeckeWeil.Money.weakenEq _ _ q414) :); have q521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q519
       (HeckeWeil.Money.payLeft _ _ _ q514 _ q520) (HeckeWeil.Money.flipEq _ _ q415) :); have q530 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 10 4096 _ _ _ (@HeckeWeil.Money.payRight 40960 _ q514 _ _
       (@HeckeWeil.Money.payRight 40960 _ _ q513 _ q489))) q529 q416 :); have q531 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q509 q516) (HeckeWeil.Money.stepLL _ _ _ q521 q530) :);
       have q543 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q532 _ q540) q542 q418 :); have q544 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q534 q539 q417) q543 :);
       have q554 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 475198 _) (HeckeWeil.Money.payLeft _ _ _ q432 _ q553) q419 :); have q558 := (fun (q420 : Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0) < HeckeWeil.Money.scale 256 q61) => have q555 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q547 q550 q420) q554 :); have q556 := (HeckeWeil.Money.stepLT _ _ _ q531
       (HeckeWeil.Money.stepTT _ _ _ q544 q555) :); have q557 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q457 q497) q556 :); (HeckeWeil.Money.crash _ q557 :) :); (HeckeWeil.Money.refuteLt _ _ q558 :)
     have q560 := HeckeWeil.Money.stepTL _ _ _ q42 (HeckeWeil.Money.flipEq _ _ q45)
     have q561 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _
       (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q5 99))
     have q562 := HeckeWeil.Money.Translate.r_le _ _ _ _ q561 (HeckeWeil.Money.NormLemma.rr (P u))
     have q563 := HeckeWeil.Money.Translate.yes _ _ q562 (@And.left _ _ (@P_bounds u))
     have q564 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q560) q563
     have q565 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q64) (HeckeWeil.Money.DB.evenPos _ 40000 q564)
     have q571 := fun (q566 : 0 < q72) (q567 : 0 ≤ q69) => have q570 := (fun (q568 : q71 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q567 q568) q566 :); (HeckeWeil.Money.refuteLe _ _ q570 :)
     have q574 := HeckeWeil.Money.DB.scaleSame 3299999999999999999999 0 q72
     have q577 := fun (q572 : 0 < q73) => have q576 := (fun (q573 : q72 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q574 q573) q572 :); (HeckeWeil.Money.refuteLe _ _ q576 :)
     have q578 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q64) (HeckeWeil.Money.DB.evenNN (P u) 20000)
     have q579 := HeckeWeil.Money.DB.mulNN _ _ q578 (@HeckeWeil.Money.DB.mulNN _ s (@HeckeWeil.Money.DB.evenNN q50 2) (@HeckeWeil.Money.relax _ s (@WorkshopV.pos u D s W)))
     have q580 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have q581 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
     have q582 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
     have q583 := HeckeWeil.Money.NormLemma.tr _ _ _ q580 (HeckeWeil.Money.NormLemma.tr _ _ _ q581 q582)
     have q584 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q583
     have q585 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q584
     have q586 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
     have q587 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q585 q586)
     have q588 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q587 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 63) q587)
       (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
     have q589 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 6399999999999999999999 0 6499999999999999999999 0 rfl
     have q590 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q587 (HeckeWeil.Money.NormLemma.tr _ _ _ q588 q589)
     have q591 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 6499999999999999999999 0 6599999999999999999999 0 rfl
     have q592 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q50 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q6 _)) (HeckeWeil.Money.NormLemma.qp_nat 3)
     have q593 := HeckeWeil.Money.NormLemma.tr _ _ _ q592 (HeckeWeil.Money.NormLemma.rpnat q50 3)
     have q594 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q6 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 4) q593
     have q595 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q594
     have q596 := HeckeWeil.Money.NormLemma.tr _ _ _ q595 (@HeckeWeil.Money.NormLemma.ticomm s _)
     have q597 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A) :)
     have q598 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have q599 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
     have q600 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q598 q599)
     have q601 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q600
     have q602 := HeckeWeil.Money.NormLemma.tr _ _ _ q601 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
     have q603 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q602
     have q604 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q603)
     have q605 := HeckeWeil.Money.NormLemma.tr _ _ _ q604 (HeckeWeil.Money.NormLemma.ti1' q69)
     have q606 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q596 (HeckeWeil.Money.NormLemma.tr _ _ _ q597 q605)
     have q607 := HeckeWeil.Money.NormLemma.tr _ _ _ q606 (HeckeWeil.Money.NormLemma.ticomm q71 q69)
     have q608 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q590 q591) q607
     have q609 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q610 := HeckeWeil.Money.NormLemma.tr _ _ _ q609 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
     have q611 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q608 q610
     have q612 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 6599999999999999999999 0) q72 (HeckeWeil.Money.NormLemma.qp 0 1)
     have q613 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q72 _)) (@HeckeWeil.Money.NormLemma.tr _ _ q73
       (@HeckeWeil.Money.NormLemma.tiass' _ _ q72) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q72 q72 (@HeckeWeil.Money.NormLemma.qp_mul 6599999999999999999999 0 0 1 3299999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q72)))
     have q614 := HeckeWeil.Money.NormLemma.tr _ _ _ q611 (HeckeWeil.Money.NormLemma.tr _ _ _ q612 q613)
     have q615 := HeckeWeil.Money.Translate.rdiv ((C0 + (C0 + r0)) * (fundV u s * blurV u)) 2
     have q616 := HeckeWeil.Money.NormLemma.tr _ ((OfScientific.ofScientific 1 false 20 + (OfScientific.ofScientific 1 false 20 + 64 * OfScientific.ofScientific 1 false 20)) * (s * L u ^ 4 * (1 / P u ^ (44 * A))) * 2⁻¹ :) _ q615 q614
     have q617 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (20 * A) :)
     have q618 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 19) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have q619 := HeckeWeil.Money.NormLemma.qp_mul 19 0 1999 0 39999 0 rfl
     have q620 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 20 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 20 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q618 q619)
     have q621 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q620
     have q622 := HeckeWeil.Money.NormLemma.tr _ _ _ q621 (HeckeWeil.Money.NormLemma.rpnat (P u) 39999)
     have q623 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (20 * A)) q622
     have q624 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q623)
     have q625 := HeckeWeil.Money.NormLemma.tr _ _ _ q624 (HeckeWeil.Money.NormLemma.ti1' (q64⁻¹))
     have q626 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q596 (HeckeWeil.Money.NormLemma.tr _ _ _ q617 q625)
     have q627 := HeckeWeil.Money.NormLemma.tr _ _ _ q626 (HeckeWeil.Money.NormLemma.ticomm q71 (q64⁻¹))
     have q628 := HeckeWeil.Money.Translate.r_le _ (fundV u s * tolV u) _ _ q616 q627
     have q631 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q67) (HeckeWeil.Money.DB.evenNN (P u) 44000)
     have q634 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q560) q563
     have q635 := HeckeWeil.Money.DB.logPosLe _ _ q560 (HeckeWeil.Money.weakenEq _ _ q45)
     have q636 := HeckeWeil.Money.LogConst.powBound 32 1 4096 20662 rfl
     have q637 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q638 := HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl
     have q639 := HeckeWeil.Money.LogConst.splitLog 34603007 1 20 32 rfl
     have q640 := HeckeWeil.Money.LogConst.splitLog 3299999999999999999999 95367431640624 1 34603007 rfl
     have q641 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
     have q642 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
     have q643 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
     have q644 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
     have q645 := HeckeWeil.Money.NormLemma.tr _ _ _ q642 (HeckeWeil.Money.NormLemma.tr _ _ _ q643 q644)
     have q646 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q645
     have q647 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q646) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
     have q648 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q647
     have q649 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
     have q650 := HeckeWeil.Money.NormLemma.tr _ _ _ q641 (HeckeWeil.Money.NormLemma.tr _ _ _ q648 q649)
     have q651 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q650
     have q652 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q50 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q6 _)) q651
     have q653 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr q61) q652
     have q654 := HeckeWeil.Money.Translate.yes _ _ q653 (@And.right _ _ (@P_bounds u))
     have q655 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q22)
     have q656 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q659 := fun (q4 : ¬(C0 + (C0 + r0)) * (fundV u s * blurV u) / 2 ≤ fundV u s * tolV u) => have q629 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q628 q4) :); have q630 := (HeckeWeil.Money.protectCut _ q577
       (HeckeWeil.Money.stepLT _ _ _ q579 q629) :); have q632 := (HeckeWeil.Money.DB.mulPP _ _ q565 (HeckeWeil.Money.protectCut _ q571 q630 q631) :); have q633 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q579 q629) :);
       have q657 := (HeckeWeil.Money.protectCut _ q326 (HeckeWeil.Money.protectCut _ q351) (HeckeWeil.Money.protectCut _ q359) (HeckeWeil.Money.protectCut _ q385) (HeckeWeil.Money.protectCut _ q404) (HeckeWeil.Money.protectCut _ q559) q47
       (HeckeWeil.Money.DB.logPosLt _ _ q632 q629) (HeckeWeil.Money.DB.mulLogP _ _ q632) (HeckeWeil.Money.DB.mulLogP _ _ q630) q633 q634 q635 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) (@HeckeWeil.Money.DB.logPosLe _ q22
       (@Real.exp_pos _) q24) q25 q636 q637 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) q638 q639 q640 HeckeWeil.Money.LogConst.upper Real.log_one q654 q655 (@Real.log_exp _) q656
       (HeckeWeil.Money.DB.powLog q5 100) (Real.log_inv q67) (HeckeWeil.Money.DB.powLog (P u) 88000) (HeckeWeil.Money.DB.mulScale 99 0 q6) (Real.log_inv q64) (HeckeWeil.Money.DB.powLog (P u) 40000) :);
       (HeckeWeil.Money.badPair _ _ q48 (HeckeWeil.Money.protectCut _ q54 q657) :)
     exact Eq.mpr (id q3) (Classical.byContradiction q659))

end OAI.NumberTheory.ShaFiniteness.Arch
