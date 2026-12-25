-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Interface
import OAI.NumberTheory.ShaAV.SF.Arch.Seed
import OAI.NumberTheory.ShaAV.SF.Arch.FoilMove
import OAI.NumberTheory.ShaAV.SF.Arch.Descent
import OAI.NumberTheory.ShaAV.SF.Arch.Charge

/- Modified from ShaFiniteness.Arch.Proof; see also credits in ShaFiniteness. -/


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Jets Arch

public instance archTheoryV [FlagTheory.{1}] : ArchTheoryV where
  prepare {u D S} t _ m J {s} W {M} l N _ hm hN := by
    let j := dyLen D.n (seedScaleV u s)
    have hj : Sized D.n j (seedScaleV u s) := dyLen_spec D.large (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := Real.log (Nat.cast (Param.r u.base))
                                                                      let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                                                                      let q4 := HeckeWeil.Money.scale 1 q3
                                                                      let q5 : ℝ := Nat.cast u.base.t
                                                                      let q6 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                                                      let q7 := HeckeWeil.Money.scale 0 q2 + q4 + q6
                                                                      have q8 := HeckeWeil.Money.payScale 1 100 q7 (HeckeWeil.Money.scale 100 q2 + q4 + q6) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _
                                                                        (@HeckeWeil.Money.payLeaf 0 100 _)))
                                                                      have q9 := HeckeWeil.Money.payScale 1 1 q7 (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3 + q6) q3 (@HeckeWeil.Money.payLeft 1 _ _ q6 q3
                                                                        (@HeckeWeil.Money.payRight 1 q4 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)))
                                                                      have q10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                                                                      have q11 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q5 _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.relax _ _
                                                                        (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                                                                      have q12 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                                                                      have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q12
                                                                      have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q13
                                                                      have q15 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5) :)
                                                                      have q16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5)) _ q15
                                                                      have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q16
                                                                      have q18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q8 q9 q10) (HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q17 q11)
                                                                      have q19 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                      have q20 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                      have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                                        (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                                                                      have q22 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q20 q21) (Param.r_eq u.base)
                                                                      have q23 := HeckeWeil.Money.DB.logPosLe _ _ q19 (HeckeWeil.Money.flipEq _ _ q22)
                                                                      have q24 := HeckeWeil.Money.payLe _ _ _ _ _ _ q17 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q23
                                                                      let q26 := q3 ^ 1003
                                                                      have q30 := fun (q25 : q26 ≤ 0) => have q29 := (fun (q27 : 0 < q3) => have q28 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q3 501) q27 :);
                                                                        (HeckeWeil.Money.absurdLt _ _ q28 q25 :) :); (HeckeWeil.Money.refuteLt _ _ q29 :)
                                                                      let q32 := q26⁻¹
                                                                      have q36 := fun (q31 : q32 ≤ 0) => have q35 := (fun (q33 : 0 < q26) => have q34 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q26) q33 :);
                                                                        (HeckeWeil.Money.absurdLt _ _ q34 q31 :) :); (HeckeWeil.Money.refuteLt _ _ q35 :)
                                                                      have q42 := fun (q37 : q32 * s ≤ 0) (q38 : 0 < s) => have q41 := (fun (q39 : 0 < q32) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q39 q38) q37 :);
                                                                        (HeckeWeil.Money.refuteLt _ _ q41 :)
                                                                      have q43 := HeckeWeil.Money.Translate.rdiv s (ParamV.L u ^ 1003 :)
                                                                      have q44 := HeckeWeil.Money.Translate.rpowN (ParamV.L u) 1003
                                                                      have q45 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _
                                                                        (@HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) (HeckeWeil.Money.NormLemma.qp_nat 1002)
                                                                      have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ q45 (HeckeWeil.Money.NormLemma.rpnat q3 1002)
                                                                      have q47 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q2 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 1003)))) _ q44 q46
                                                                      have q48 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q47)
                                                                      have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ q48 (HeckeWeil.Money.NormLemma.ticomm s q32)
                                                                      have q50 := HeckeWeil.Money.Translate.r_lt _ (seedScaleV u s) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q43 q49)
                                                                      have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                                                                      have q55 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                                                                        (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q54
                                                                      have q56 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log
                                                                        (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                                                                      have q65 := fun (q57 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q58 : HeckeWeil.Money.scale 10000
                                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q60 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                        (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                        (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q57 :);
                                                                        have q61 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                        (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                        (@HeckeWeil.Money.payLeaf 0 48045692 _))) q58 :); have q64 := (fun (q59 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                        have q62 := (HeckeWeil.Money.stepTL _ _ _ q61 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                        (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q59) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q60 q62) :) :);
                                                                        (HeckeWeil.Money.refuteLe _ _ q64 :)
                                                                      have q66 := HeckeWeil.Money.protectCut _ q65 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                      have q67 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                      have q68 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                        (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                      have q69 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q68
                                                                      have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ q69 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                      have q71 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q70
                                                                      have q72 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q71) (HeckeWeil.Money.NormLemma.rr q5)
                                                                      have q73 := HeckeWeil.Money.Translate.yes _ _ q72 (Param.t_big u.base)
                                                                      have q74 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q73
                                                                      have q75 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log
                                                                        (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                                                                      have q76 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2 + q4) _ q13
                                                                      have q77 := HeckeWeil.Money.payLt _ _ _ _ _ _ q75 q76 (HeckeWeil.Money.DB.mulPP _ _ q66 q74)
                                                                      have q80 := fun (q1 : ¬0 < seedScaleV u s) => have q51 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q50 q1) :);
                                                                        have q52 := (HeckeWeil.Money.protectCut _ q42 q51 (@WorkshopV.pos u D s W) :); have q53 := (HeckeWeil.Money.protectCut _ q30 (HeckeWeil.Money.protectCut _ q36 q52) :);
                                                                        have q78 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q55 q56 q53) q77 :); have q79 := (HeckeWeil.Money.stepLT _ _ _ q18
                                                                        (HeckeWeil.Money.stepLT _ _ _ q24 q78) :); (HeckeWeil.Money.crash _ q79 :)
                                                                      exact Classical.byContradiction q80))
    have hB : SmallPort (HCoordV u (seedGridV u) j) D.n :=
      (SmallPort.gridV u D.large (seedGrid_dyadicV u)).prod (hj.smallPadV _)
    obtain ⟨q,ho⟩ := D.room.fresh
      ((pool_smallV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small) hB W.port
    obtain ⟨c⟩ : Nonempty (Canvas t (cellsV u) (widthV u s)) :=
      Canvas.nonempty _ (by (set_option backward.isDefEq.respectTransparency false in
                             let qq2 := Real.log (Nat.cast (Param.r u.base))
                             let qq3 := HeckeWeil.Money.NormLemma.qp 99 0 * qq2
                             let qq4 := HeckeWeil.Money.scale 1 qq3
                             let qq5 : ℝ := Nat.cast u.base.t
                             let qq6 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5))
                             let qq7 := HeckeWeil.Money.scale 0 qq2 + qq4 + qq6
                             have qq8 := HeckeWeil.Money.payScale 1 100 qq7 (HeckeWeil.Money.scale 100 qq2 + qq4 + qq6) qq2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                             have qq9 := HeckeWeil.Money.payScale 1 1 qq7 (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3 + qq6) qq3 (@HeckeWeil.Money.payLeft 1 _ _ qq6 qq3 (@HeckeWeil.Money.payRight 1 qq4 _ _ qq3
                               (@HeckeWeil.Money.payLeaf 1 1 qq3)))
                             have qq10 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 qq2)
                             have qq11 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ qq5 _ (@HeckeWeil.Money.NormLemma.ticomm qq5 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                             have qq12 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5)
                             have qq13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5)) :) _ qq12
                             have qq14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3) _ qq13
                             have qq15 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5) :)
                             have qq16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5)) _ qq15
                             have qq17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 2 qq3) _ qq16
                             have qq18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq8 qq9 qq10) (HeckeWeil.Money.payLe _ _ _ _ _ _ qq14 qq17 qq11)
                             have qq19 := HeckeWeil.Money.DB.rpPos _ qq5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             have qq20 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                             have qq21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                               (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq5 qq5 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq5)))
                             have qq22 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq20 qq21) (Param.r_eq u.base)
                             have qq23 := HeckeWeil.Money.DB.logPosLe _ _ qq19 (HeckeWeil.Money.flipEq _ _ qq22)
                             have qq24 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq17 (@HeckeWeil.Money.payLeft 100 _ _ _ qq2 (@HeckeWeil.Money.payLeft 100 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 0 100 qq2))) qq23
                             let qq26 := qq3 ^ 2000
                             have qq30 := fun (qq25 : qq26 ≤ 0) => have qq29 := (fun (qq27 : 0 < qq3) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 2000 qq27) qq25 :); (HeckeWeil.Money.refuteLt _ _ qq29 :)
                             have qq36 := fun (qq31 : qq26 * s ≤ 0) (qq32 : 0 < s) => have qq35 := (fun (qq33 : 0 < qq26) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq33 qq32) qq31 :);
                               (HeckeWeil.Money.refuteLt _ _ qq35 :)
                             have qq37 := HeckeWeil.Money.Translate.rpowN (ParamV.L u) 2000
                             have qq38 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq3 (@HeckeWeil.Money.NormLemma.co₂ _ qq2 qq2 _ _ (@HeckeWeil.Money.NormLemma.rr qq2)
                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq2 _)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                             have qq39 := HeckeWeil.Money.NormLemma.tr _ _ _ qq38 (HeckeWeil.Money.NormLemma.rpnat qq3 1999)
                             have qq40 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq2 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ qq37 qq39
                             have qq41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) qq40
                             have qq42 := HeckeWeil.Money.NormLemma.tr _ _ _ qq41 (HeckeWeil.Money.NormLemma.ticomm s qq26)
                             have qq43 := HeckeWeil.Money.Translate.r_lt _ (widthV u s) _ _ (HeckeWeil.Money.NormLemma.rr 0) qq42
                             have qq46 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq2) _ (HeckeWeil.Money.payLeaf 1 1 qq3)
                             have qq47 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5)) :) _ qq46
                             have qq48 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 qq2 + qq4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5) + HeckeWeil.Money.scale 100 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5))) :)
                             have qq58 := fun (qq50 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq51 : HeckeWeil.Money.scale 10000 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq53 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq50 :);
                               have qq54 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                               (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq51 :); have qq57 := (fun (qq52 : Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq55 := (HeckeWeil.Money.stepTL _ _ _ qq54 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq52) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq53 qq55) :) :); (HeckeWeil.Money.refuteLe _ _ qq57 :)
                             have qq59 := HeckeWeil.Money.protectCut _ qq58 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                             have qq60 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have qq61 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                             have qq62 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq61
                             have qq63 := HeckeWeil.Money.NormLemma.tr _ _ _ qq62 (@HeckeWeil.Money.NormLemma.ti1' _)
                             have qq64 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq63
                             have qq65 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq64) (HeckeWeil.Money.NormLemma.rr qq5)
                             have qq66 := HeckeWeil.Money.Translate.yes _ _ qq65 (Param.t_big u.base)
                             have qq67 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq66
                             have qq68 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 qq2 + qq4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5) + HeckeWeil.Money.scale 100 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5))) :)
                             have qq69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq2 + qq4) _ qq13
                             have qq70 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq68 qq69 (HeckeWeil.Money.DB.mulPP _ _ qq59 qq67)
                             have qq73 := fun (qq1 : ¬0 < widthV u s) => have qq44 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq43 qq1) :); have qq45 := (HeckeWeil.Money.protectCut _ qq36 qq44
                               (@WorkshopV.pos u D s W) :); have qq49 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq47 qq48 (HeckeWeil.Money.protectCut _ qq30 qq45) :); have qq71 := (HeckeWeil.Money.stepLT _ _ _ qq24
                               (HeckeWeil.Money.stepLT _ _ _ qq49 qq70) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq18 qq71) :)
                             exact Classical.byContradiction qq73)) (NeZero.pos _)
    obtain ⟨Y,hs,hy⟩ := c.enlargeV hm J l W.pos hj q
    exact ⟨Y, descentV (chargeV t J W l) hm
      (c.seedV hm J W l hy q ho hs)
      (Canvas.start_roundV hm W l q ho hs hB)
      (c.comparator_foilV hm J l W hy) hN⟩

end OAI.NumberTheory.ShaFiniteness
