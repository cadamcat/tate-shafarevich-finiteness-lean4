-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
import OAI.NumberTheory.ShaAV.MX.Loc.Cutoff
public import OAI.NumberTheory.ShaAV.MX.Arena
public import OAI.NumberTheory.ShaAV.MX.Loc.Criteria
public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI

/-!
## The full grid as site configuration

At each complex place in an arena, use as cutoff sites all grid points;
their addresses are the images under `lens`. Both coarse and formal tests
read a pair of samples at sites in this common configuration.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.Loc

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness.Jets Real Classical Filter

private lemma separated {n d : ℕ} [NeZero d] {x y : GridV n d} (h : x ≠ y) :
    1 / (d:ℝ) ≤ dist x.val y.val := by
  rw [dist_eq_norm, div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d:ℝ))]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp
    (sub_ne_zero.mpr (show x.val ≠ y.val from fun he => h (Subtype.ext he)))
  have hk : d • (x.val - y.val) i = 0 := congrFun (GridV.val_killed (x-y)) _
  have hord := Nat.le_of_dvd (NeZero.pos d) (addOrderOf_dvd_of_nsmul_eq_zero hk)
  apply (AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,NeZero.pos d,hk⟩) hi).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul (Nat.cast_le.mpr hord) (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)

set_option maxHeartbeats 4000000 in
private lemma many (u : ParamV) :
    (Fintype.card (u.Grid u.D) : ℝ) ≤ exp (u.L ^ 3) := by
  rw [GridV.card, Nat.cast_pow, ← exp_log (pow_pos (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                        have q3 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) q2
                                                        have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                        have q5 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                                        have q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
                                                        have q7 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q4 q6
                                                        have q8 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q7 (Param.r_eq u.base)
                                                        have q9 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q3 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q8)
                                                        have q10 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q9
                                                        have q11 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                                        have q12 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q11
                                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99))
                                                        have q13 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                                        have q14 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q12 q13
                                                        have q15 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q14 (@And.left _ _ (@ParamV.P_bounds u))
                                                        have q16 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q10 q15
                                                        have q17 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q16
                                                        have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.D u))
                                                        have q19 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
                                                        have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
                                                        have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q13 q20
                                                        have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
                                                        have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22
                                                        have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q19 q23
                                                        have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q18 q24
                                                        have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q25 (ParamV.D_real u)
                                                        have q27 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q17 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q26)
                                                        have q29 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (ParamV.D u)))) => OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q27 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1)
                                                        exact byContradiction q29) : 0 < (u.D:ℝ)) _), log_pow]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := log (Nat.cast (ParamV.D u))
   let q3 : ℝ := Nat.cast (Param.r u.base)
   let q4 := log q3
   let q5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q4
   let q6 := log q5
   have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 532377600000000 q6
   let q8 := log q4
   let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 q8
   have q10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q7
   let q11 := q5 ^ 3
   let q12 := log q11
   let q13 := log q2
   let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q13
   let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q12 + q14)
   have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q10
   let q17 : ℝ := Nat.cast u.dim
   let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log q17)
   let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002358005270996775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997566606693537575 (log 1) + q18)
   let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q19
   have q21 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q16
   let q22 := q2 * q17
   let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log q22)
   let q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q22
   let q25 := log q24
   let q26 := q23 + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q25
   let q27 : ℝ := Nat.cast u.base.t
   let q28 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q27
   let q29 := log q28
   let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 q29
   let q31 := log q27
   let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 q31
   let q33 := q30 + q32
   let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997211688470996775 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q33
   let q35 := q26 + q34
   let q36 := q27 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
   let q37 := log q36
   let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q37
   let q39 := log (ParamV.P u)
   let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log q39)
   let q41 := log (q5 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999)
   let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 q41
   let q43 := q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q44 := q35 + (q38 + q40 + q43)
   have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q21
   let q46 := q9 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
   let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 532377600000000 q6
   let q48 := q9 + q47
   let q49 := q48 + q15
   let q50 := q20 + q49
   have q51 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200000000 3 (q20 + (q46 + q15) + q44) (q50 + q44) q6 q45
   have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q12
   have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q52
   have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q53
   have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q54
   have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q55
   have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q56
   have q58 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q51 q57 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q12 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q5 3))
   have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q59
   have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q60
   let q62 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q12
   let q63 := q62 + q14
   let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q63
   let q65 := q46 + q64
   have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q65 _ q61
   have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q66
   let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q19 + q65
   let q69 := q68 + q44
   have q70 := OAI.NumberTheory.HeckeWeil.Money.payScale 354918220766208 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q69 (q20 + q65 + q44) 1 q67
   have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918220766208 354918220766208 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q71
   have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q72
   have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q65 _ q73
   have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.payScale 354918220766208 1 q69 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 709836441532416
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q19 + q65 + q44)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q75
   have q77 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q70 q76 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q78 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q58 q77
   have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 354918220766208 q40 _ q38 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918220766208 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918220766208 354918220766208 _)))
   have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q79
   have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q80
   have q82 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q75 q81 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997566606693537575 709836445081600 (log 1)
   have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q83
   have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002358005270996775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q84
   have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q85
   have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q65 _ q86
   let q88 := OAI.NumberTheory.HeckeWeil.Money.scale 709836441532416 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log q39)
   let q89 := q38 + q88
   have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q35 + (q89 + q43)) _ q87
   have q91 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   have q92 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 709836445081600 _) q90 q91
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q93
   have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q94
   have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q89 _ q95
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q96
   let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002358005270996775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999998276443138619175 (log 1) + q18))
   let q99 := q98 + q65
   have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q97
   let q101 := q35 + (q89 + (q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q102 := OAI.NumberTheory.HeckeWeil.Money.payScale 354918222540800 1 (q99 + q101) (q99 + (q35 + (q89 + (q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q100
   have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q103
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q104
   have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q89 _ q105
   have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q106
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q107
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q102 q108
   have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 354918222540800 q64 _ q46 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918222540800 _ _ q63 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918222540800 354918222540800 _)))
   have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q110
   have q112 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q109 q111 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q113 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q92 q112
   have q114 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q82 q113
   have q115 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q78 q114
   have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001648168825915175 709836445081600 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q117 := OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997921524916078375 (log 1) + q18
   have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q116
   have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q118
   let q120 := OAI.NumberTheory.HeckeWeil.Money.scale 709836445081600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q63
   let q121 := q46 + q120
   have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q121 _ q119
   have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q122
   let q124 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001648168825915175
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q117)
   let q125 := q124 + q121
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payScale 354918222540800 2 (q125 + q101) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002358005270996775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q117) + q121 + q101) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q123
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997921524916078375 354918222540800 (log 1)
   have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q127
   have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002358005270996775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q128
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q129
   have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q121 _ q130
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q131
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q126 q132
   have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q103
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q134
   have q136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q89 _ q135
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q136
   have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q137
   have q139 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q133 q138 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   let q140 := q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q140 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q38 q88 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q37))
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q141
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q142
   let q144 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q37
   let q145 := q144 + q88
   let q146 := q145 + q140
   let q147 := q125 + (q35 + q146)
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payScale 1774592 100000000 q147 (q125 + (q35 + (q89 + q140))) q37 q143
   have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997211688470996775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1774592 q32 _ q30 q31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918222540800 1774592 q31))
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q149
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q150
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q151
   have q153 := OAI.NumberTheory.HeckeWeil.Money.payScale 1774592 1 q147
     (q125 + (q26 + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997211688470996775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q30 + OAI.NumberTheory.HeckeWeil.Money.scale 354918224315392 q31)) + q146)) q31 q152
   have q154 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q27
   have q155 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q154
   have q156 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q155
   have q157 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q156
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q148 q153 q157
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999996856770248455975 354918222540800 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q160 := OAI.NumberTheory.HeckeWeil.Money.scale 1774592 q31
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q30 + q160) _ q159
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q161
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q162
   have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q163
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997211688470996775 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 354918222540800 q160 _ q30 q31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1774592 354918222540800 q31))
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q165
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q166
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q167
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q164 q168
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918222540800 354918222540800 q29
   have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q170
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999996856770248455975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q171
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q172
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q173
   have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q174
   have q185 := fun (q176 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q177 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q179 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q176 :); have q180 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q177 :); have q183 := (fun (q178 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q181 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q180 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q178) :);
     have q182 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q179 q181 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q182 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q183 :)
   have q186 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q185 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q187 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q188 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q189 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q190 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q191 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q190 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q192 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q188 q191
   have q193 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q192 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q194 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q187 q193
   have q195 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q194
   have q196 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q195 q154
   have q197 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q196 (Param.t_big u.base)
   have q198 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q197
   have q199 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q186 q198
   have q200 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q199
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q175 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q200)
   have q202 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q201
   have q203 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q139 q202
   let q204 := OAI.NumberTheory.HeckeWeil.Money.scale 709836445081600 q29
   let q205 := OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999996856770248455975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q204 + q160)
   let q206 := q26 + q205
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q206 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q140 q145 q41 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q42 _ q41
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q41)))
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q207
   let q209 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q41
   let q210 := q145 + (q209 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   let q211 := q206 + q210
   let q212 := q125 + q211
   have q213 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1000000 q212 (q125 + (q206 + q146)) q41 q208
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459377459200 q46 _ q120 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459377459200 _ _ q9 q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459377459200 q6)))
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q214
   let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 177459377459200 q6
   let q217 := q9 + q216
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1000001 q212 (q124 + (q217 + q120) + q211) q6 q215
   let q221 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q27)
   let q224 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
   let q225 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4
   let q227 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
   let q228 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q221
   let q229 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q28 + q228
   let q230 := q227 + q224 + q229
   let q231 := q225 + q224
   have q232 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q230 (q231 + q229) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q225 q224 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q4)))
   let q233 := q227 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q5
   have q234 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q230 (q233 + q229) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q229 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q224 _ q227 q5
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)))
   have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q28
   have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q228 _ q236
   have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q237
   have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q221
   let q240 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q28
   have q241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q240 _ q239
   have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q241
   let q246 := q240 + q228
   have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q224 _ q225 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5))
   have q248 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q231 + q246)
   have q255 := fun (q219 : 0 < q28) (q220 : q221 ≤ q4) (q222 : q221 = q28) (q223 : q224 = q225) => have q235 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q232 q234 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q223) :);
     have q243 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q238 q242 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q222) :); have q244 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q235 q243 :);
     have q245 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q242 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q233 _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q227 q225 _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q4))) q220 :); have q253 := (fun (q226 : q5 < 0) => have q249 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q247 q248 q226 :);
     have q250 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q249 (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q246 q229 q231 q28 q237) q219) :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q245 q250 :); have q252 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q244 q251 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q252 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q253 :)
   have q256 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q257 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q27 q256
   have q258 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q259 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q258 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q27 q27 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q154))
   have q260 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q259
   have q261 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q260 (Param.r_eq u.base)
   have q262 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q257 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q261)
   have q263 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q27 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q264 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q263 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q256)
   have q265 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q4
   have q266 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q255 q199 q262 q264 q265
   have q267 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 1000000 999999 q266
   have q268 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q267
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q213 q218 q268
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918222540800 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q270
   let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
   let q273 := q272 + q216
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q273 _ q271
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q274
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q275
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 354918222540800 q8
   have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q216 _ q277
   have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeft 354918222540800 q273 q217 q120 q8 q278
   have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight 354918222540800 (q273 + q120) (q217 + q120) q124 q8 q279
   have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q280
   have q282 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q276 q281
   have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459377459200 354918222540800 q6
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q272 _ q283
   let q285 := q272 + q47
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft 354918222540800 q273 q285 q64 q6 q284
   have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q286
   have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q287
   have q301 := fun (q289 : q224 = q225) (q290 : q221 = q28) (q291 : q221 ≤ q4) (q292 : 0 < q28) => have q294 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q242 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q233 _ q246 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q227 q225 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q4))) q291 :); have q299 := (fun (q293 : q5 ≤ 0) => have q295 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q231 _ q229 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q224 _ q225 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q293 :);
     have q296 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q246 q229 _ q28 q237) q292) q295 :); have q297 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q294 q296 :); have q298 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ q230 _ q225 q224 q232 q234 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q224 q225 q289))
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q28 q221 q238 q242 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q221 q28 q290))) q297 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q298 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q299 :)
   have q302 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q301 q265 q264 q262 q199
   have q303 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q302
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q288 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q303)
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q210 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q26 q205 q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ q23 q25
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q25)))
   let q306 := q285 + q64
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q124 + q306) _ q305
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001648168825915175 177459200000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q309 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q308
   have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q309
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q306 _ q310
   let q312 := q23 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q25
   let q313 := q312 + q205
   let q314 := q313 + q210
   have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q311
   have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q210 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q312 _ q205 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q23 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 _)))
   let q317 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001825628025915175
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q117)
   have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q317 + q306) _ q316
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q315 q318
   let q321 := log (rexp q11)
   let q323 := log (rexp q24)
   let q327 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q24
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q327 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)
   let q329 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q323
   let q330 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q321 + q329
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q330 _ q328
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q321
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ q332
   let q334 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
   let q335 := q327 + q334
   have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q335 _ q333
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q323
   let q340 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q321
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q340 _ q339
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q335 _ q341
   have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q334 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q24)
   have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q340 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q323) _ q343
   let q347 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q24
   have q348 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q347 + q334 + q330)
   have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q347 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)
   have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q330 _ q349
   let q352 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q352 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q24)
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q330 _ q353
   have q355 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q327 + q352 + q330)
   have q362 := fun (q320 : q321 = q11) (q322 : q323 = q24) (q324 : q321 < q323) (q325 : 0 < q11) => have q337 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q331 q336 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q320) :);
     have q338 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q322 :); have q345 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q344 q338 :); have q346 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q337 q345 :);
     have q351 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q348 q350 q325 :); have q360 := (fun (q326 : q24 ≤ 0) => have q356 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q354 q355 q326 :);
     have q357 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q351 q356 :); have q358 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q321 q323
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q321 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q340 _ q321 q332)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q330 _ q323
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q329 _ q323 q339)) q324) q357 :); have q359 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q346 q358 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q359 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q360 :)
   have q363 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 2 u.dim
   have q364 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q365 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q17
   have q366 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q364 q365
   have q367 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q363 q366
   have q368 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q367 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q369 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q368 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q17 q2)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q17 q2)))
   have q370 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q369
   have q371 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L u) 3
   have q372 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 2
   have q373 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)) q372
   have q374 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q5 2
   have q375 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q373 q374
   have q376 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ q371 q375
   have q377 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q376
   have q378 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q370 q377
   have q382 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.oddSame q5 1) q302
   have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 q14 _ q62 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 q13))
   have q392 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q285 _ q391
   have q393 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q317 _ q392
   have q394 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q393
   have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 177459200000000 (log q17)
   have q396 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997921524916078375 (log 1)) _ q395
   have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001825628025915175 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q396
   have q398 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q397
   let q399 := OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q62 + OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 q13)
   let q400 := q285 + q399
   have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q398
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q401
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q394 q402
   have q406 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q22
   have q411 := fun (q404 : 0 < q24) => have q409 := (fun (q405 : q22 ≤ 0) => have q407 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q406 q405 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q407 q404 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q409 :)
   have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1825628025915175 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q417 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400000000 (log q17)
   let q418 := OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997921524916078375 (log 1) + q417
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q418 _ q416
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q419
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q420
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q421
   let q423 := OAI.NumberTheory.HeckeWeil.Money.scale 1825628025915175 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q418
   let q424 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q423 + q400 + q314
   have q425 := OAI.NumberTheory.HeckeWeil.Money.payScale 511999741440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q424
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001825628025915175
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q418) + q400 + q314) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q422
   let q426 := OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q423 + q400 + q314
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payScale 511999741440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q424 q426 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q314 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q400 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q423 _ q60)))
   have q428 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q425 q427 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 1648168825915175 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q418 _ q430
   have q432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q431
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q432
   have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q433
   let q435 := OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q418) + q400
   let q436 := q435 + q314
   have q437 := OAI.NumberTheory.HeckeWeil.Money.payScale 86649956675 19021 q436 q426 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q434
   have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q93
   have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q209 _ q438
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q145 _ q439
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q313 _ q440
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q435 _ q441
   let q443 := q209 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payScale 86649956675 4096 q436 (q435 + (q313 + (q145 + q443))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q442
   have q445 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q437 q444 q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q443 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 354918220766208 q40 q88 q144 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918220766208 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918220766208 354918220766208 _)))
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q313 _ q447
   have q449 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q435 _ q448
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1774592 354918220766208 q31
   have q451 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q204 _ q450
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999996856770248455975 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q451
   have q453 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q452
   let q454 := q144 + q40
   let q455 := q454 + q443
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q455 _ q453
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q435 _ q456
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q449 q457 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q27 (@exp_pos _) q197)
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999996856770248455975 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q460 := q204 + q32
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q460 _ q459
   have q462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q461
   have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q455 _ q462
   have q464 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q435 _ q463
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997921524916078375 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999996856770248455975
     (log 1)
   have q466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q417 _ q465
   have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q466
   have q468 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q467
   have q469 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q468
   let q470 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q460
   let q471 := q312 + q470
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q471 + q455) _ q469
   have q473 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q483 := fun (q474 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q475 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q477 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q474 :); have q478 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q475 :); have q481 := (fun (q476 : 1 ≤ log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q479 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q478 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q476) :);
     have q480 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q477 q479 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q480 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q481 :)
   have q484 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q483 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q485 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q473 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q186 q484
   have q486 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q464 q472 q485
   have q487 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q458 q486
   have q488 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q446 q487
   have q490 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q443 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q40 q144 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 _)))
   have q491 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q471 _ q490
   let q492 := OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 10239994828799999999999999999999999999999999999999999999999999999999999999999999999999999999999999994778295164534350 (log 1) + q417))
   let q493 := q492 + q400
   have q494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q491
   have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q41
   have q496 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918222540800 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q495
   let q497 := q144 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q39))
   have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q497 _ q496
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q471 _ q498
   have q500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q499
   have q501 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q39
   have q504 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q4
   have q509 := fun (q502 : 0 < q5) => have q507 := (fun (q503 : q4 ≤ 0) => have q505 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q504 q503 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q505 q502 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q507 :)
   have q510 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q509 q302
   let q512 := log (q3 ^ 100)
   let q518 := q227 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q39
   let q519 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q28
   let q520 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q221
   let q521 := q520 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q512
   let q522 := q519 + q521
   let q523 := q225 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q39 + q522
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q518 + q522) q523 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q227 q225 _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q4)))
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q512
   have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q520 _ q525
   have q527 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q519 _ q526
   have q528 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q518 _ q527
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q221
   have q531 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q512) _ q530
   have q532 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q240 _ q531
   have q533 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q518 _ q532
   have q538 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q240 _ q526
   let q539 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q4
   let q540 := q539 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q39
   have q541 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q540 _ q538
   have q542 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q539 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q39)
   let q543 := q240 + q521
   have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q543 _ q542
   let q546 := q539 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q39
   have q547 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (q546 + q543)
   have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q28
   have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q521 _ q548
   have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight 68 q543 q522 q546 q28 q549
   have q552 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q522 _ q542
   have q553 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q540 + q522) q523 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32 q540 _ q522 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32 q539 q225 _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q4)))
   have q560 := fun (q511 : q512 = q225) (q513 : q221 = q28) (q514 : q221 ≤ q4) (q515 : q512 ≤ q39) (q516 : 0 < q28) => have q529 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q524 q528
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q511) :); have q534 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q518 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q240 q519 _ q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q28))) q533 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q513) :);
     have q535 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q533 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q518 _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q227 _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q4))) q514 :); have q536 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q534 q535 :); have q537 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q529 q536 :);
     have q545 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q541 q544 q515 :); have q551 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q547 q550 q516 :); have q558 := (fun
     (q517 : q39 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) => have q554 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q552 q553 q517 :); have q555 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q551 q554 :);
     have q556 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q545 q555 :); have q557 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q537 q556 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q557 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q558 :)
   have q561 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 100
   have q562 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q257 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q261)
   have q563 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q562
   have q564 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q565 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q564 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 99))
   have q566 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q567 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q565 q566
   have q568 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q567 (@And.left _ _ (@ParamV.P_bounds u))
   have q569 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q563 q568
   have q570 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q560 q561 q264 q262 q569 q199
   have q571 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 q8
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 5) _ _ _ q501 q510 q570
   have q572 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q39
   have q573 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1000001 6
   have q574 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) (10 ^ 6)
   have q575 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1000000
   have q576 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 6
   have q577 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q578 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 5
   have q579 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q577 q578
   have q580 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q581 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q582 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q580 q581
   have q583 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q579 q582
   have q584 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q576 q583
   have q585 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q584
   have q586 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 999999 0
   have q587 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q585 q586
   have q588 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q575 q587
   have q589 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q590 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q588 q589
   have q591 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q574 q590
   have q592 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q573 q591
   have q593 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)) q592
   have q594 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 1.000001) _ _ q572 q593
   have q595 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q594 (@And.right _ _ (@ParamV.P_bounds u))
   have q596 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q571 q595
   have q597 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q494 q500 q596
   have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q170
   have q599 := OAI.NumberTheory.HeckeWeil.Money.payRight 354918222540800 q33 q460 (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q29 q598
   let q600 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q33
   have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight 354918222540800 q600 q470 q312 q29 q599
   let q602 := q497 + q43
   have q603 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q602 _ q601
   have q604 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q603
   let q605 := q312 + q600 + q602
   have q606 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 354918222540800 q400 _ q492 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918222540800 q285 q48 q399 q8
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354918222540800 q272 q9 q47 q8 q277)))
   have q607 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q28
   have q611 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q221) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q28)
   have q612 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q611
   have q613 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q221
   have q614 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q240 _ q613
   have q615 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q614
   have q621 := fun (q608 : q221 = q28) (q609 : q221 ≤ q4) => have q616 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q612 q615 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q608) :); have q619 := (fun (q610 : q4 < q28) =>
     have q617 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q221 q4 q615 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q609)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q612 q610) :);
     have q618 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q616 q617 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q618 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q619 :)
   have q622 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q621 q264 q262
   have q623 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q607 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q199 q622
   have q624 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q604 q606 q623
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997566606693537575 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997211688470996775
     (log 1)
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q417 _ q625
   have q627 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q626
   have q628 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q627
   let q629 := q48 + q399
   have q630 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q629 _ q628
   have q631 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ q630
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200000000 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997211688470996775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q633 := OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997566606693537575 (log 1) + q417
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q633 _ q632
   have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q634
   have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q629 _ q635
   have q637 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ q636
   let q638 := OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997389147670996775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q633)
   let q639 := q638 + q629
   have q640 := OAI.NumberTheory.HeckeWeil.Money.payScale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997211688470996775 1
     (OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q633) + q629 + q605) (q639 + q605) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q637
   have q641 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997211688470996775 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q642 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ q641
   have q643 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q642
   have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q602 _ q643
   have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q639 _ q644
   have q646 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q640 q645
   have q647 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q473 1
   have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
   have q654 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q653
   have q660 := fun (q648 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q649 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q651 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q648 :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q649 :); have q658 := (fun
     (q650 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q655 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q654 q650 :);
     have q656 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q652 q655 :); have q657 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q651 q656 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q657 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q658 :)
   have q661 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q660 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q662 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q647 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q661
   have q663 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q631 q646 q662
   have q664 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q624 q663
   have q665 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q597 q664
   have q666 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997389147670996775 4968857600000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q667 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q633 _ q666
   have q668 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q667
   let q669 := q48 + q64
   have q670 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q669 _ q668
   let q671 := q312 + q34
   let q672 := q671 + q602
   have q673 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q670
   let q674 := OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002358005270996775
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q633)
   let q675 := q674 + q669
   have q676 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200000000 28 (q638 + q669 + q672) (q675 + q672) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q673
   have q677 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q40 q144 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 _)))
   have q678 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q671 _ q677
   have q679 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q675 _ q678
   have q680 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q676 q679
   have q681 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q501 28
   have q689 := fun (q682 : 0 < q22) (q683 : 0 ≤ q17) => have q687 := (fun (q684 : q2 ≤ 0) => have q685 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q684 q683 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q685 q682 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q687 :)
   have q690 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q365
   let q693 := log (ParamV.P u ^ 200000000)
   let q701 := OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q39
   have q702 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q693
   let q703 := OAI.NumberTheory.HeckeWeil.Money.scale 6843545600 q28
   have q704 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q703 _ q702
   let q705 := OAI.NumberTheory.HeckeWeil.Money.scale 6843545600 q221
   let q706 := q705 + OAI.NumberTheory.HeckeWeil.Money.scale 68435456 q512
   have q707 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q706 _ q704
   let q708 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q2
   let q709 := OAI.NumberTheory.HeckeWeil.Money.scale 6843545600 q4
   let q710 := q708 + (q709 + q701)
   have q711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q710 _ q707
   let q712 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q693
   let q713 := q703 + q712
   let q714 := q713 + q706
   have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q714 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 200000000 _ _ q708 q39 (@OAI.NumberTheory.HeckeWeil.Money.payRight 200000000 q701 _ q709 q39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 268435456 200000000 q39)))
   let q716 := q710 + q714
   let q717 := OAI.NumberTheory.HeckeWeil.Money.scale 468435456 q39
   let q718 := q708 + (q709 + q717)
   let q719 := q718 + q714
   have q720 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 200000000 q716 q719 q39 q715
   have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6843545600 q4
   have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q717 _ q723
   have q725 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q708 _ q724
   have q726 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q714 _ q725
   let q727 := q708 + (q227 + q717)
   have q728 := OAI.NumberTheory.HeckeWeil.Money.payScale 68435456 100 (q727 + q714) q719 q4 q726
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q713 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68435456 _ _ q705 q512 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68435456 68435456 q512))
   have q730 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q727 _ q729
   have q733 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6843545600 q28
   have q734 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q712 _ q733
   let q735 := q240 + q712
   let q736 := OAI.NumberTheory.HeckeWeil.Money.scale 136870912 q512
   have q737 := OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 q735 q713 (q705 + q736) q28 q734
   have q738 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q727 _ q737
   have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6843545600 6843545600 q221
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q736 _ q739
   have q741 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q735 _ q740
   have q742 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q727 _ q741
   have q746 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q718 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68435456 q706 _ q735 q512 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68435456 _ q736 q705 q512
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68435456 68435456 q512)))
   have q747 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q735 + q706) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68435456 _ _ q708 q39 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68435456 q717 _ q709 q39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 468435456 68435456 q39)))
   have q750 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q714 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 268435456 _ _ q708 q39 (@OAI.NumberTheory.HeckeWeil.Money.payRight 268435456 q701 _ q709 q39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 268435456 268435456 q39)))
   let q751 := q708 + (q709 + OAI.NumberTheory.HeckeWeil.Money.scale 536870912 q39)
   have q752 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 268435456 q716 (q751 + q714) q39 q750
   have q760 := fun (q692 : q693 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q39) (q694 : q512 = q225) (q695 : q221 = q28) (q696 : q221 ≤ q4) (q697 : q512 ≤ q39) (q698 : 0 < q28) (q699 : q2 ≤ q693) =>
     have q721 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q692 :); have q722 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q711 q720 q721 :); have q731 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q728 q730
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q694) :); have q732 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q722 q731 :); have q743 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q738 q742
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q695) :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q743 (@OAI.NumberTheory.HeckeWeil.Money.payLe 6843545600 _ _ _ q221 q4 q742
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 q727 q718 _ q4 q725) q696) :); have q745 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q732 q744 :);
     have q748 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q746 q747 q697 :); have q749 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q748 (@OAI.NumberTheory.HeckeWeil.Money.payLt 6843545599 _ _ _ _ q28
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 6843545600 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 6843545600 _ q714 _ q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 q735 q713 q706 q28 q734)) q698) :);
     have q754 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q710 _ q714 q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q708 _ _ q2
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2))) q711 q699 :); have q758 := (fun (q700 : q701 ≤ q2) => have q753 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q752
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q710 _ q714 q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q708 _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2))) q700 :);
     have q755 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q753 q754 :); have q756 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q749 q755 :); have q757 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q745 q756 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q757 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q758 :)
   have q761 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q762 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q563 q568
   have q763 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q762
   have q764 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.D u))
   have q765 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q766 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q767 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q566 q766
   have q768 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q769 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q767 q768
   have q770 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q765 q769
   have q771 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q764 q770
   have q772 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q771 (ParamV.D_real u)
   have q773 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q763 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q772)
   have q774 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q772
   have q775 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q773 q774
   have q776 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q760 q761 q561 q264 q262 q569 q199 q775
   have q779 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ _ q23 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q25))
   let q780 := q454 + q43
   have q781 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q779
   have q782 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q674 + q49) _ q781
   have q783 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11
   have q784 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24
   have q793 := fun (q785 : q321 = q11) (q786 : q323 = q24) (q787 : q321 < q323) => have q791 := (fun (q788 : q24 ≤ q11) => have q789 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q321 q323 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q321 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q340 _ q321 q332))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q330 _ q323 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q329 _ q323 q339)) q787) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q24 q11
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q335 _ q330 q24 q343) q331 q788) :); have q790 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q11 q321 q331 q336 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q321 q11 q785)) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q323 q24 q342 q344
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q323 q24 q786))) q789 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q790 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q791 :)
   have q797 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414399999999999999999999999999999999999999999999999999999999999999999999999999999999999999997566606693537575 (log 1)) _ q395
   have q798 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5119997414400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002358005270996775 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q797
   have q799 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3549182207662080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 354918220766208
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q798
   have q800 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q799
   have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q35 + q780) _ q800
   have q802 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q454 _ q43 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 q144 q38 q40 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200000000 q37)))
   have q803 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ q802
   have q804 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
   have q805 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q36
   have q806 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q188 q365
   have q807 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q806 (And.left (ParamV.dim_bounds u))
   have q808 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q807
   let q810 : ℝ := Nat.cast u.Y
   have q813 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q810
   have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q36) _ q813
   have q815 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q17) _ q814
   have q816 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q810) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q36)
   have q817 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q17) _ q816
   have q823 := fun (q809 : q810 ≤ q36) (q811 : q17 ≤ q810) => have q818 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q815 q817 q809 :); have q821 := (fun (q812 : q36 < q17) =>
     have q819 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q36 q17 q817 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17)) q812)
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q17 q810 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17)) q815 q811) :);
     have q820 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q818 q819 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q820 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q821 :)
   have q824 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q810
   have q825 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
   have q826 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
   have q827 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
   have q828 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
   have q829 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q577 q828
   have q830 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q831 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q832 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q830 q831
   have q833 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q829 q832
   have q834 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q827 q833
   have q835 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q834
   have q836 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
   have q837 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q835 q836
   have q838 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q188 q837
   have q839 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q840 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q838 q839
   have q841 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q826 q840
   have q842 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q825 q841
   have q843 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q154 q842
   have q844 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q824 q843
   have q845 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q844 (ParamV.y_small u)
   have q846 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q365 q824
   have q847 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q846 (And.right (ParamV.dim_bounds u))
   have q848 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q823 q845 q847
   have q849 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q804 _ _ _ q805 q808 q848
   have q850 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q801 q803 q849
   have q856 := fun (q1 : ¬rexp (Nat.cast (2 * u.dim) * q2) ≤ rexp (ParamV.L u ^ 3)) => have q379 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q378 q1 :); have q380 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q379 :);
     have q381 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ (exp_pos q11) q380 :); have q383 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q362 (log_exp q11) (log_exp q24) q381 q382 :);
     have q384 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q383 :); have q385 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q384 :); have q386 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q307 q319 q385 :);
     have q387 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q304 q386 :); have q388 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q269 q387 :); have q389 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q203 q388 :);
     have q390 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q115 q389 :); have q412 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q411 q383 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q412 :);
     have q414 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q413 :); have q415 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q318 q403 q414 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q415 q428 :);
     have q489 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q429 q488 :); have q691 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q689 q412 q690 :); have q777 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) _ q701 _ q681 q691 q776 :); have q778 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q639 _ q13
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 _ q629 q638 q13 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 q64 q399 q48 q13 q391))) q680 q777 :);
     have q794 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q793 (log_exp q11) (log_exp q24) q381 :); have q795 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q783 _ _ _ q784 q382 q794 :);
     have q796 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200000000 _ q675 _ q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 q49 q669 q674 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200000000 q15 q64 q48 q12 q54))) q782 q795 :); have q851 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q796 q850 :);
     have q852 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q778 q851 :); have q853 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q665 q852 :); have q854 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q489 q853 :);
     have q855 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q390 q854 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q855 :)
   exact byContradiction q856)

private lemma sep (u : ParamV) {x y : u.Grid u.D} (h : x ≠ y) :
    exp (-u.L ^ 2) ≤ dist x.val y.val := by
  apply le_trans _ (separated h)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (ParamV.D u)
   let q3 : ℝ := Nat.cast (Param.r u.base)
   let q4 := log q3
   have q14 := fun (q5 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q6 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q8 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q5 :); have q9 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q6 :); have q12 := (fun (q7 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q10 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q7) :);
     have q11 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q8 q10 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q11 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q12 :)
   have q15 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q14 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q16 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q19 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q17 q20
   have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q16 q22
   have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q23
   let q25 : ℝ := Nat.cast u.base.t
   have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q25
   have q27 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q24 q26
   have q28 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q27 (Param.t_big u.base)
   have q29 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q28
   have q30 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q15 q29
   let q32 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q25)
   let q33 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q25
   have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q32) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q33)
   have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q36
   have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q33) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32)
   have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q38
   have q45 := fun (q31 : q32 = q33) (q34 : q32 ≤ q4) => have q40 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q39 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q31) :); have q43 := (fun (q35 : q4 < q33) =>
     have q41 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q32 q4 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q34)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q33 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q37 q35) :);
     have q42 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q40 q41 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q42 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q43 :)
   have q46 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q25 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q47 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q48 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q46 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q47)
   have q49 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q25 q47
   have q50 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q51 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q50 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q25 q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q26))
   have q52 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q51
   have q53 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q52 (Param.r_eq u.base)
   have q54 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q49 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q53)
   have q55 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q45 q48 q54
   have q56 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q30 q55
   let q58 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q4
   have q60 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q4
   have q65 := fun (q57 : q58 ≤ 0) => have q63 := (fun (q59 : 0 < q4) => have q61 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q60 q59 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q61 q57 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q63 :)
   let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q58
   let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4
   let q70 := log (q3 ^ 100)
   let q71 := log (ParamV.P u)
   let q74 := log q2⁻¹
   let q75 := log q2
   let q76 := q58 ^ 2
   let q77 := -q76
   let q78 := log (rexp q77)
   let q79 := log (ParamV.P u ^ 200000000)
   let q81 := log q76
   let q82 := log q58
   let q83 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q82
   let q84 := log q77
   let q85 := log q4
   let q86 := q58 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999
   let q87 := log q86
   let q88 := log q71
   let q96 := log q25
   have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q82
   let q117 := OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 q85
   have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q116
   let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q81
   let q120 := OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q119
   have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q118
   have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 22859240913250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1))) _ q121
   let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q84
   let q124 := log q33
   let q125 := OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 q124
   let q126 := q125 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 q96
   let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391238000000 q88
   let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q127
   let q129 := OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391238000000 q87
   let q130 := q129 + (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q131 := q128 + q130
   let q132 := q123 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q126 + q131
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q122
   let q134 := q117 + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 q82
   let q135 := q134 + q120
   let q136 := OAI.NumberTheory.HeckeWeil.Money.scale 22859240913250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) + q135
   let q137 := OAI.NumberTheory.HeckeWeil.Money.scale 51200051199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391157391238 q82
   let q138 := q117 + q137 + q120
   let q139 := OAI.NumberTheory.HeckeWeil.Money.scale 22859240913250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) + q138 + q132
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 2 (q136 + q132) q139 q82 q133
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 22859240913250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q120 _ q134 q81
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q119 _ _ q81
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q81)))
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q141
   have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q84
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q144
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q145
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q131 _ q146
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q136 _ q147
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 22859240913250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q151
   have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) _ q152
   have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q153
   let q155 := OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q84
   let q156 := q155 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q157 := q156 + q126
   let q158 := q157 + q131
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q154
   let q160 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) + q135
   let q161 := q160 + q158
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payScale 2285924091325 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q161 (q136 + q158) 1 q159
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2285924091325 2285924091325 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q163
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) _ q164
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q165
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q166
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payScale 2285924091325 1 q161 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4571848182650
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112
     (log 1)) + q135 + q158) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q167
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 q128 _ q130 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 _ _ q127 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2285924091325 2285924091325 _)))
   have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q170
   have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2285924091325 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999912533546334787 (log 1)
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q175
   have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q176
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q177
   let q179 := OAI.NumberTheory.HeckeWeil.Money.scale 4571848182650 (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q127
   let q180 := q157 + (q179 + q130)
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q178
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 _ q120 q134 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 _ _ q119 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 _)))
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q184
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q186
   have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q187
   have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q188
   have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q189
   let q191 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q119
   let q192 := q134 + q191
   let q193 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log 1)) + q192
   have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q193 _ q190
   let q195 := q157 + (q179 + (q129 + (OAI.NumberTheory.HeckeWeil.Money.scale 102399897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999829638940852224 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q196 := q193 + q195
   have q197 := OAI.NumberTheory.HeckeWeil.Money.payScale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 1 (q193 + q180) q196 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q194
   have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999829638940852224 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q198
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q199
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q200
   have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q201
   have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q193 _ q202
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q197 q203
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622 102399897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999829638940852224
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log 1)) _ q207
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q208
   have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q192 _ q209
   have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q195 _ q210
   have q212 := OAI.NumberTheory.HeckeWeil.Money.payScale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 2 q196
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log 1)) + q192 + q195) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q211
   have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2285924091325 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q213
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q214
   have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q192 _ q215
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q195 _ q216
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q212 q217
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q191 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 _ _ q117 q82
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 q82))
   have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1))) _ q220
   have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q195 _ q221
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q223
   let q225 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q82
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q117 + q225) _ q224
   have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1))) _ q226
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q195 _ q227
   have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 _ _ q120 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 q117 _ q225 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 q85)))
   have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q195 _ q229
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q228 q230
   have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391238000000 q87
   have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999829638940852224 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q233
   have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q234
   have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q235
   let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 102399897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999831924864943549 q85
   let q238 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437
     (log 1)) + (q237 + q225 + q120)
   have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q238 _ q236
   let q240 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q87
   let q241 := q179 + (q240 + (OAI.NumberTheory.HeckeWeil.Money.scale 102399897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999829638940852224 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   let q242 := q157 + q241
   let q243 := q238 + q242
   have q244 := OAI.NumberTheory.HeckeWeil.Money.payScale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391238 1000000 q243 (q238 + q195) q87 q239
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51200051199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391157391238 _ _ q120 q82
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 51200051199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391157391238 q225 q137 q237 q82
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51200051199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391157391238 q82)))
   have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q245
   let q247 := q237 + q137 + q120
   let q248 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1)) + q247
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payScale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391238 1000001 q243 (q248 + q242) q82 q246
   have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2285924091325 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q255
   let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q96
   have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q125 + q257) _ q256
   have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q258
   have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q259
   have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2285924091325 q96
   have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q261
   have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q262
   have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q264
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q260 q265
   have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2285924091325 2285924091325 q124
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q257 _ q267
   let q269 := q155 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q268
   have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q270
   have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q271
   let q275 := OAI.NumberTheory.HeckeWeil.Money.scale 4571848182650 q124
   let q276 := q269 + (q275 + q257)
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q276 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 _ _ q179 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 _ _ q240 _ q187))
   have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q277
   let q279 := q240 + (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q280 := q276 + (q179 + q279)
   let q281 := q248 + q280
   have q282 := OAI.NumberTheory.HeckeWeil.Money.payScale 12499987499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979203972272 4096 q281 (q248 + (q276 + q241)) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q278
   have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 442575991024999999999999999999999999999999999999999999999999999999999999999999999999999999999999999332271307956846 237774762224999999999999999999999999999999999999999999999999999999999999999999999999999999999999999604417960557984
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1)) _ q283
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q284
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q247 _ q285
   have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q280 _ q286
   let q288 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 680350753249999999999999999999999999999999999999999999999999999999999999999999999999999999999999998936689268514830
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1)) + q247
   have q289 := OAI.NumberTheory.HeckeWeil.Money.payScale 12499987499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979203972272 19022 q281 (q288 + q280) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q287
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q276 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 q128 q179 q279 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 _ _ q127 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2285924091325 2285924091325 _)))
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q292
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q128 + q279) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2285924091325 _ _ q269 q96 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2285924091325 q257 _ q275 q96 q261))
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q294
   let q297 := q269 + (q275 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 q96)
   have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q297 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391238000000 _ q128 q279 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391238000000 _ q127 _ q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999919391238000000 q88)))
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q298
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q233
   let q301 := OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q88
   have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q301 _ q300
   have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q297 _ q302
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q303
   have q305 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q71
   have q312 := fun (q306 : 0 < q58) => have q310 := (fun (q307 : q4 ≤ 0) => have q308 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q60 q307 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q308 q306 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q310 :)
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 373151060449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999434056901410208 307199692799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1)) _ q319
   have q321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q320
   let q322 := OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 q85 + q137 + q120
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q322 _ q321
   let q324 := q297 + (q301 + q130)
   have q325 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q324 _ q323
   let q326 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 373151060449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999434056901410208
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1)) + q322
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payScale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 6 (q326 + q324)
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 680350753249999999999999999999999999999999999999999999999999999999999999999999999999999999999999998936689268514830
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437
     (log 1)) + q322 + q324) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q325
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 680350753249999999999999999999999999999999999999999999999999999999999999999999999999999999999999998936689268514830
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 _ _ q120 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 _ q237 q137 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 q85)))
   have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q324 _ q328
   have q330 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q327 q329
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 q88
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q331
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q332
   have q334 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q297 _ q333
   have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q334
   let q338 := OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 q88 + q130
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q338 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2285924091325 q126 _ q269 q124 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 q125 q275 _ q124 q267))
   have q340 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q339
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 373151060449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999434056901410208
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 _ _ q120 q85 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 _ q117 q137 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 2285924091325 q85)))
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q269 + q126 + q338) _ q341
   let q345 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 373151060449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999434056901410208
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1)) + q138
   have q346 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q345 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q338 q84
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q269 q126 q84
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q123 q155 _ q84 q144)))
   have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 373151060449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999434056901410208 1433600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064003617511764
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1)) _ q347
   have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q348
   have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ q349
   let q351 := q123 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q126
   let q352 := q351 + q338
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q352 _ q350
   let q354 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 373152494049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999498060518921972
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 (log 1)) + q138
   have q355 := OAI.NumberTheory.HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 28 (q345 + q352) (q354 + q352) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q353
   have q356 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q351 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q128 q130 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q127 _ q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999917105394517437 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q88)))
   have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q354 _ q356
   have q358 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q355 q357
   have q359 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q305 28
   have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 2285924091325 (log 1)
   have q364 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 373152494049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999498060518921972 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q363
   have q365 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q364
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ q365
   let q367 := q351 + q131
   have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q367 _ q366
   have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 373152494049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999498060518921972 4571848182650 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) _ q369
   have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q370
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ q371
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q367 _ q372
   let q374 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 373152494049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) + q138
   have q375 := OAI.NumberTheory.HeckeWeil.Money.payScale 2285924091325 2 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 373152494049999999999999999999999999999999999999999999999999999999999999999999999999999999999999999498060518921972
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112
     (log 1)) + q138 + q367) (q374 + q367) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q373
   have q376 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q374 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 q351 _ q131 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2285924091325 _ _ q126 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2285924091325 _ _ q123 _ q255)))
   have q377 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q375 q376
   have q378 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q379 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q378 2
   have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622 32976400625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) _ q385
   have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q386
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ q387
   have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q388
   let q390 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2285924091325
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340176093424999999999999999999999999999999999999999999999999999999999999999999999999999999999999999502632367104622
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914819470426112 (log 1)) + q138 + q132
   have q391 := OAI.NumberTheory.HeckeWeil.Money.payScale 3297640062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q390 (q374 + q132) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q389
   have q392 := OAI.NumberTheory.HeckeWeil.Money.payScale 3297640062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q390 q139 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 22859240913250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q132 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 22859240913250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q138 _ q153))
   have q401 := fun (q66 : q67 = q68 → q32 = q33 → 0 < q58 → q4 ≤ q32 → 0 < q33) (q69 : q67 = q68 → q70 = q68 → q70 ≤ q71 → 0 < q58 → OAI.NumberTheory.HeckeWeil.Money.scale 32 q4 ≤ q71)
     (q72 : q67 = q68 → q70 = q68 → q70 ≤ q71 → 0 < q58 → OAI.NumberTheory.HeckeWeil.Money.scale 64 q4 < q71)
     (q73 : q74 = -q75 → q77 = q77 → q78 = q77 → q79 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q71 → q75 ≤ q79 → q74 < q78 → 0 < q76 → -q77 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q71)
     (q80 : q81 = q83 → q84 = q81 → log 1 = 0 → log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) → log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → q82 = log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + q85 → OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q87 = OAI.NumberTheory.HeckeWeil.Money.scale 1000001 q82 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 19022 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q88 ≤ q87 → OAI.NumberTheory.HeckeWeil.Money.scale 6 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q85 < q88 → q84 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 28 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q88 → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q89 : q33 ≤ q4) (q90 : q74 < q78) (q91 : q75 ≤ q79) (q92 : q70 ≤ q71)
     (q93 : q4 ≤ q32) (q94 : q32 = q33) (q95 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q96)
     (q97 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 19022 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q98 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q99 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     (q100 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q101 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q102 : log 1 = 0) (q103 : q71 ≤ q86) (q104 : q70 = q68) (q105 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q106 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q107 : q79 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q71) (q108 : q78 = q77) (q109 : q84 = q81) (q110 : q77 = q77) (q111 : q81 = q83) (q112 : q67 = q68) (q113 : q74 = -q75) (q114 : @LT.lt ℝ _ 0 1) =>
     have q143 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q140 q142 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q111) :); have q149 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q142 q148
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q109) :); have q150 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q143 q149 :); have q169 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q162 q168
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q106) :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q167 q171 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q105) :);
     have q173 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q169 q172 :); have q174 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q150 q173 :); have q182 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q102 :);
     have q183 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q181
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 51199948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999912533546334787 _) q182 :);
     have q205 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q185 q204 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q99) :); have q206 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q183 q205 :);
     have q219 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q203 q218 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q98) :); have q290 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q289 q97 :);
     have q296 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q293 q295 q95 :); have q393 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q391 q392 q100 :); have q399 := (fun (q115 : 0 < q58) =>
     have q232 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q222 q231 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q82 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q4 q115)) :);
     have q250 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q249 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpQ q58 1000000 999999
     (@OAI.NumberTheory.HeckeWeil.Money.relax _ q58 q115))) :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q232 q250 :); have q252 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q219 q251 :);
     have q253 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q206 q252 :); have q254 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q174 q253 :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _
     (q66 q112 q94 q115 q93) :); have q274 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q266 q272 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q273) :); have q291 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q274 q290 :);
     have q313 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q312 q115 :); have q314 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 q85 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 5) _ _ _ q305 q313 (q69 q112 q104 q92 q115) :); have q315 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q314 q103 :);
     have q316 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q299 q304 q315 :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q296 q316 :); have q318 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q291 q317 :);
     have q336 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q4) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 q85
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 6) _ _ _ q305 q313 (q72 q112 q104 q92 q115) :); have q337 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q330 q335 q336 :);
     have q343 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q340 q342 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q33 q124 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q33) _ q4 q85
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) (q66 q112 q94 q115 q93) q89) :); have q344 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q337 q343 :); have q360 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q115 :);
     have q361 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q77) _ (OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q71) _ q359 (OAI.NumberTheory.HeckeWeil.Money.DB.negGt _ q360)
     (q73 q113 q110 q108 q107 q91 q90 q360) :); have q362 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q346 q358 q361 :); have q380 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q115 :);
     have q381 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 1000000 999999 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q115) :); have q382 := (q80 q111 q109 q102 q99 q98 q380 q381 q101 q97 q315 q336 q361 :);
     have q383 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q379 q114 q382 :); have q384 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q368 q377 q383 :); have q394 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q384 q393 :);
     have q395 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q362 q394 :); have q396 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q344 q395 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q318 q396 :);
     have q398 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q254 q397 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q398 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q399 :)
   let q407 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q58
   let q408 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q33
   let q409 := q408 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q32
   let q410 := q68 + q407 + q409
   have q411 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q410 (q68 + q67 + q409) q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q67 q68 q58
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q58)))
   let q412 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q407
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q410 (q412 + q409) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q409 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q68 _ q407 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4)))
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q32
   have q418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q408 _ q417
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q412 _ q418
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q33
   let q421 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q32
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q421 _ q420
   have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q412 _ q422
   let q426 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q33 + q421
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q412 + q426)
   have q428 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q58)
   have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q426 _ q428
   have q437 := fun (q402 : q67 = q68) (q403 : q32 = q33) (q404 : 0 < q58) (q405 : q4 ≤ q32) => have q414 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q402 :);
     have q415 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q411 q413 q414 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q403 :);
     have q424 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q419 q423 q416 :); have q425 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q415 q424 :);
     have q430 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q427 q429 q404 :); have q431 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q68 _ q67 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q409 _ q32 q418) q405 :); have q435 := (fun (q406 : q33 ≤ 0) =>
     have q432 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q33 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q426 _ q33 q422)
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q406) q431 :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q430 q432 :); have q434 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q425 q433 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q434 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q435 :)
   have q438 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q437
   let q444 := OAI.NumberTheory.HeckeWeil.Money.scale 2500 q4
   let q445 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q70
   let q446 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q71 + q445
   let q447 := q444 + q407 + q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 1 q447 (q444 + OAI.NumberTheory.HeckeWeil.Money.scale 17 q58 + q446) q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 _ _ _ q58
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 q407 _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q58)))
   let q449 := OAI.NumberTheory.HeckeWeil.Money.scale 4200 q4 + q407 + q446
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 100 q447 q449 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 _ _ q446 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 q444 _ q407 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2500 1700 q4)))
   let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 1700 q4 + q407
   let q454 := q453 + q446
   have q455 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 q454 q449 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ q446 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ q407 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 2500 q4)))
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q70
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25 q71) _ q458
   have q460 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q453 _ q459
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q71
   have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q445 _ q461
   have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight 25 q446 (OAI.NumberTheory.HeckeWeil.Money.scale 50 q71 + q445) q453 q71 q462
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 32 q454 q447 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 q453 _ q446 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 _ q444 q407 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 800 q4)))
   have q473 := fun (q439 : q67 = q68) (q440 : q70 = q68) (q441 : q70 ≤ q71) (q442 : 0 < q58) => have q451 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q439 :);
     have q452 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q448 q450 q451 :); have q456 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q455 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q446 _ q453 q70
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q445 _ _ q70 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q70))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q440) :);
     have q457 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q452 q456 :); have q464 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q460 q463 q441 :); have q467 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.payZero 17 q447) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 _ _ q446 q58 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 q407 _ q444 q58
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q58))) q442 :); have q471 := (fun (q443 : q71 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) => have q466 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q463 q465 q443 :);
     have q468 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q466 q467 :); have q469 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q464 q468 :); have q470 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q457 q469 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q470 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q471 :)
   have q474 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q473
   have q480 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 1 q447 (q444 + OAI.NumberTheory.HeckeWeil.Money.scale 9 q58 + q446) q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9 _ _ q446 q58
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 9 q407 _ q444 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9 q58)))
   let q481 := OAI.NumberTheory.HeckeWeil.Money.scale 3400 q4 + q407 + q446
   have q482 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 100 q447 q481 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 900 _ _ q446 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 900 q444 _ q407 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2500 900 q4)))
   let q485 := OAI.NumberTheory.HeckeWeil.Money.scale 900 q4 + q407 + q446
   have q486 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 q485 q481 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ q446 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ q407 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 900 2500 q4)))
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 64 q485 q447 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1600 _ _ q446 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1600 _ q444 q407 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 900 1600 q4)))
   have q497 := fun (q475 : q67 = q68) (q476 : q70 = q68) (q477 : q70 ≤ q71) (q478 : 0 < q58) => have q483 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q475 :);
     have q484 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q480 q482 q483 :); have q487 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q486 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q446 _ _ q70 q459)
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q476) :); have q488 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q484 q487 :); have q491 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.payZero 9 q447) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9 _ _ q446 q58 (@OAI.NumberTheory.HeckeWeil.Money.payRight 9 q407 _ q444 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9 q58))) q478 :);
     have q495 := (fun (q479 : q71 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q4) => have q490 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q446 _ _ q71 q462) q489 q479 :);
     have q492 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q490 q491 :); have q493 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 25 _ q485 _ q70 q71
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q446 _ _ q70 q459) (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q446 _ _ q71 q462) q477) q492 :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q488 q493 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q494 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q495 :)
   have q498 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q497
   have q507 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 524288 524288 q75
   have q508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 524288 q74) _ q507
   let q509 := OAI.NumberTheory.HeckeWeil.Money.scale 524288 q79
   let q510 := OAI.NumberTheory.HeckeWeil.Money.scale 524288 q78 + q509
   have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q510 _ q508
   let q512 := OAI.NumberTheory.HeckeWeil.Money.scale 133663 q76
   let q513 := OAI.NumberTheory.HeckeWeil.Money.scale 104857600000000 q71
   let q514 := q512 + (OAI.NumberTheory.HeckeWeil.Money.scale 524288 q77 + q513)
   have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q511
   have q516 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q515
   have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 524288 524288 q74
   have q518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1048576 q75) _ q517
   have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q510 _ q518
   have q520 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q519
   have q522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q512 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133663 _ _ q513 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 390625 133663 q77))
   let q523 := OAI.NumberTheory.HeckeWeil.Money.scale 1048576 q74 + OAI.NumberTheory.HeckeWeil.Money.scale 1048576 q75
   let q524 := q523 + q510
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q524 _ q522
   have q526 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 133663 q76
   let q527 := OAI.NumberTheory.HeckeWeil.Money.scale 390625 q77 + q513
   have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q527 _ q526
   have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q524 _ q528
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q529
   let q534 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q76
   have q535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q534 + q527) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ q510 q523 q78 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 524288 _ _ q509 q78
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q78)))
   let q536 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q78
   have q537 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q523 + (q536 + q509)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 q527 _ q534 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 524288 _ _ q513 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 390625 524288 q77)))
   let q540 := OAI.NumberTheory.HeckeWeil.Money.scale 914913 q77
   let q541 := q534 + (q540 + q513)
   have q542 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q541 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ q523 q79 (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ q509 q536 q79
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q79)))
   let q543 := q523 + (q536 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q79)
   have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q543 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 104857600000000 _ _ q534 q71 (@OAI.NumberTheory.HeckeWeil.Money.payRight 104857600000000 q513 _ q540 q71
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 104857600000000 104857600000000 q71)))
   let q545 := q534 + (q540 + OAI.NumberTheory.HeckeWeil.Money.scale 209715200000000 q71)
   have q546 := OAI.NumberTheory.HeckeWeil.Money.payScale 524288 200000000 (q541 + q543) (q545 + q543) q71 q544
   have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q79
   have q552 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q536 _ q551
   have q553 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1048576 q74 + OAI.NumberTheory.HeckeWeil.Money.scale 524288 q75) _ q552
   have q554 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ q553
   have q556 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 524288 q78
   have q557 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q509 _ q556
   let q558 := OAI.NumberTheory.HeckeWeil.Money.scale 524288 q74 + OAI.NumberTheory.HeckeWeil.Money.scale 524288 q75
   have q559 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q558 _ q557
   have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ q559
   let q563 := q558 + q510
   have q564 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q563 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 104857600000000 _ _ q534 q71 (@OAI.NumberTheory.HeckeWeil.Money.payRight 104857600000000 q513 _ q540 q71
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 104857600000000 104857600000000 q71)))
   have q565 := OAI.NumberTheory.HeckeWeil.Money.payScale 390625 268435456 (q541 + q563) (q545 + q563) q71 q564
   have q566 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q563 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 390625 _ _ q534 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 390625 _ q540 q513 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 524288 390625 q77)))
   have q567 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q566
   have q574 := fun (q499 : q74 = -q75) (q500 : q77 = q77) (q501 : q78 = q77) (q502 : q79 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q71) (q503 : q75 ≤ q79) (q504 : q74 < q78) (q505 : 0 < q76) =>
     have q521 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q516 q520 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q499) :); have q531 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q500 :);
     have q532 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q525 q530 q531 :); have q533 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q521 q532 :); have q538 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q501 :);
     have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535 q537 q538 :); have q547 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q502 :);
     have q548 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q542 q546 q547 :); have q549 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q539 q548 :); have q550 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q533 q549 :);
     have q555 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ q543 q545 q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 524288 _ q523 _ q75
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ _ q75 q507))) q554 q503 :); have q561 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 524288 _ _ q545 q74
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 524288 _ _ _ q74 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 524288 _ _ _ q74 q517))) q560 q504 :); have q562 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q555 q561 :); have q572 := (fun
     (q506 : OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q71 < -q77) => have q568 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q565 q567 q506 :); have q569 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q568
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 133662 _ _ _ _ q76 (@OAI.NumberTheory.HeckeWeil.Money.payZero 133663 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133663 _ q514 q563 q76
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133663 q534 q512 _ q76 q526)) q505) :); have q570 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q562 q569 :); have q571 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q550 q570 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q571 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q572 :)
   have q575 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q574
   have q589 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5185530814464 10371072 q82
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q589
   let q591 := OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 q85
   have q592 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q591 _ q590
   have q593 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 36337400492084 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1))) _ q592
   let q594 := OAI.NumberTheory.HeckeWeil.Money.scale 5185536 q81
   let q595 := OAI.NumberTheory.HeckeWeil.Money.scale 5185536 q84
   let q596 := OAI.NumberTheory.HeckeWeil.Money.scale 5185536000000 q88
   let q597 := q595 + q596
   let q598 := OAI.NumberTheory.HeckeWeil.Money.scale 5185536000000 q87
   let q599 := q598 + (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q600 := q594 + q597 + q599
   have q601 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q600 _ q593
   let q602 := OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 q82
   let q603 := q591 + (q602 + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
   let q604 := OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 36337400492084 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) + q603
   let q605 := OAI.NumberTheory.HeckeWeil.Money.scale 5185541185536 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   let q606 := q591 + q605
   have q607 := OAI.NumberTheory.HeckeWeil.Money.payScale 5185536 2 (q604 + q600) (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 36337400492084 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1)) + q606 + q600) q82 q601
   have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5185536 5185536 q81
   have q609 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q597 _ q608
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q599 _ q609
   have q611 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q604 _ q610
   have q613 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5185536 5185536 q84
   have q614 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q613
   have q615 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q594 _ q614
   have q616 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q599 _ q615
   have q617 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q604 _ q616
   have q619 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5185530814464 (log 1)
   have q620 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36337400492084 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q619
   have q621 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1) _ q620
   have q622 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q603 _ q621
   let q623 := OAI.NumberTheory.HeckeWeil.Money.scale 10371072 q84
   let q624 := q594 + (q623 + q596)
   let q625 := q624 + q599
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q625 _ q622
   have q631 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q602 _ q631
   have q633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q591 _ q632
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 36337400492084 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q633
   have q635 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q625 _ q634
   have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5185530814464 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q637 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q636
   have q638 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q598 _ q637
   have q639 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q624 _ q638
   let q640 := q591 + (q602 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
   let q641 := OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 36337400492084 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log 1)) + q640
   have q642 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q641 _ q639
   let q643 := q624 + (q598 + (OAI.NumberTheory.HeckeWeil.Money.scale 10371061628928 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   let q644 := q641 + q643
   have q645 := OAI.NumberTheory.HeckeWeil.Money.payScale 5185530814464 1 (q641 + q625) q644 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q642
   have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5185530814464 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q647 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10371061628928 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q646
   have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q598 _ q647
   have q649 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q624 _ q648
   have q650 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q641 _ q649
   have q651 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q645 q650
   have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36337400492084 10371061628928 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q654 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q653
   have q655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1) _ q654
   have q656 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q640 _ q655
   have q657 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q656
   have q658 := OAI.NumberTheory.HeckeWeil.Money.payScale 5185530814464 2 q644 (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q640 + q643) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q657
   have q659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q619
   have q660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1) _ q659
   have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q640 _ q660
   have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q661
   have q663 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q658 q662
   have q665 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5185530814464 q82
   have q666 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q665
   have q667 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q591 _ q666
   have q668 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1))) _ q667
   have q669 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q668
   have q670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185530814464 _ _ q591 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185530814464 _ _ q225 _ q631))
   have q671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q670
   have q672 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5185530814464 5185530814464 q85
   let q673 := q225 + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q674 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q673 _ q672
   have q675 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1))) _ q674
   have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q675
   have q677 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q671 q676
   have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5185536000000 q87
   have q683 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10371061628928 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q682
   have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q624 _ q683
   let q685 := OAI.NumberTheory.HeckeWeil.Money.scale 10371061628928 q85
   let q686 := OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) + (q685 + q673)
   have q687 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q686 _ q684
   let q688 := q624 + (q240 + (OAI.NumberTheory.HeckeWeil.Money.scale 10371061628928 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   let q689 := q686 + q688
   have q690 := OAI.NumberTheory.HeckeWeil.Money.payScale 5185536 1000000 q689 (q686 + q643) q87 q687
   have q691 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5185541185536 q82
   have q692 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q691
   have q693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q685 _ q692
   have q694 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1))) _ q693
   have q695 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q688 _ q694
   let q696 := q685 + q605
   let q697 := OAI.NumberTheory.HeckeWeil.Money.scale 1306053901325 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) + q696 + q688
   have q698 := OAI.NumberTheory.HeckeWeil.Money.payScale 5185536 1000001 q689 q697 q82 q695
   have q700 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1306053901325 1
   have q701 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) _ q700
   have q702 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q696 _ q701
   have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q688 _ q702
   let q704 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 46708462121012 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) + q696 + q688
   have q705 := OAI.NumberTheory.HeckeWeil.Money.payScale 188436575 6931 q704 q697 1 q703
   have q706 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 46708462121012 1884365750000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q707 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1)) _ q706
   have q708 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q707
   have q709 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q696 _ q708
   have q710 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q688 _ q709
   let q711 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 48592827871012 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) + q696
   let q712 := q711 + q688
   have q713 := OAI.NumberTheory.HeckeWeil.Money.payScale 188436575 10000 q704 q712 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q710
   let q715 := q240 + (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q716 := q624 + q715
   let q717 := q711 + q716
   have q718 := OAI.NumberTheory.HeckeWeil.Money.payScale 1265998734 4096 q717 q712 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185530814464 _ q688 q711 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185530814464 _ _ q624 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185530814464 _ _ q240 _ q637)))
   have q719 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 48592827871012 24081827918148 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q720 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1)) _ q719
   have q721 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q720
   have q722 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q696 _ q721
   have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q716 _ q722
   let q724 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 72674655789160 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) + q696
   have q725 := OAI.NumberTheory.HeckeWeil.Money.payScale 1265998734 19022 q717 (q724 + q716) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q723
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q715 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185536000000 _ _ q594 q88 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185536000000 _ q596 q623 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5185536000000 q88)))
   have q730 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q724 _ q729
   have q732 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 41561470902376 31113184886784 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q733 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1)) _ q732
   have q734 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q733
   have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q606 _ q734
   let q736 := q594 + (q623 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q88) + q599
   have q737 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q736 _ q735
   let q738 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 41561470902376 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) + q606
   have q739 := OAI.NumberTheory.HeckeWeil.Money.payScale 5185530814464 6 (q738 + q736) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 72674655789160 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1)) + q606 + q736) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q737
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q739 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5185530814464 _ q724 q736 q85 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185530814464 q606 q696 _ q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5185530814464 q591 q685 q605 q85 q672)))
   have q741 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q599 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185530814464 _ _ q594 q88 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185530814464 _ _ q623 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5185530814464 q88)))
   have q742 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q738 _ q741
   have q745 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 q88) _ q613
   have q746 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q594 _ q745
   have q747 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q599 _ q746
   have q748 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q738 _ q747
   have q749 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 41561470902376 145195008 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q750 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1)) _ q749
   have q751 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q750
   have q752 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q606 _ q751
   let q753 := q594 + (q595 + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 q88) + q599
   have q754 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q753 _ q752
   let q755 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 41561616097384 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464
     (log 1)) + q606
   have q756 := OAI.NumberTheory.HeckeWeil.Money.payScale 5185536 28 (q738 + q753) (q755 + q753) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q754
   have q757 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q599 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185536 _ q597 q594 q88 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185536 _ q596 q595 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5185530814464 5185536 q88)))
   have q758 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q755 _ q757
   have q759 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q756 q758
   have q761 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36337400492084 5224215605300 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q762 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1)) _ q761
   have q763 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q762
   have q764 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q606 _ q763
   have q765 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q600 _ q764
   have q766 := OAI.NumberTheory.HeckeWeil.Money.payScale 1306053901325 4 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 36337400492084 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5185530814464 (log 1)) + q606 + q600) (q755 + q600) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q765
   have q774 := fun (q576 : q81 = q83) (q577 : q84 = q81) (q578 : log 1 = 0) (q579 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) (q580 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q581 : q82 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + q85)
     (q582 : OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q87 = OAI.NumberTheory.HeckeWeil.Money.scale 1000001 q82) (q583 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q584 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 19022 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q585 : q88 ≤ q87) (q586 : OAI.NumberTheory.HeckeWeil.Money.scale 6 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q85 < q88)
     (q587 : q84 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 28 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q88) => have q612 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q607 q611
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q576) :); have q618 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q611 q617 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q577) :);
     have q627 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q578 :); have q628 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q626 (@OAI.NumberTheory.HeckeWeil.Money.payZero 5185530814464 _) q627 :);
     have q629 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q618 q628 :); have q630 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q612 q629 :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q635 q651
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q579) :); have q664 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q650 q663 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q580) :);
     have q678 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q669 q677 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q82 _ q581) :); have q679 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q664 q678 :);
     have q680 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q652 q679 :); have q681 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q630 q680 :); have q699 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q690 q698
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q582) :); have q714 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q705 q713 q583 :); have q726 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q718 q725 q584 :);
     have q727 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q714 q726 :); have q728 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q699 q727 :); have q731 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q730
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185536000000 _ _ q724 q87 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5185536000000 q715 q599 _ q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5185536000000 q240 q598 _ q87 q682))) q585 :);
     have q743 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q740 q742 q586 :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q731 q743 :);
     have q760 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q748 q759 q587 :); have q772 := (fun (q588 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q767 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q766 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1306053901325 _ _ q600 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1306053901325 _ _ q606 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1306053901325 _ _ _ _ q700))) q588 :); have q768 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q760 q767 :); have q769 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q744 q768 :);
     have q770 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q728 q769 :); have q771 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q681 q770 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q771 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q772 :)
   have q775 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q774
   have q776 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q49 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q53)
   have q777 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q776
   have q778 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q779 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q778 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 99))
   have q780 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q781 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q779 q780
   have q782 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q781 (@And.left _ _ (@ParamV.P_bounds u))
   have q783 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q777 q782
   have q784 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q783
   have q785 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q786 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q787 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q780 q786
   have q788 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q789 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q787 q788
   have q790 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q785 q789
   have q791 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q790
   have q792 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q791 (ParamV.D_real u)
   have q793 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q784 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q792)
   have q794 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q2) q793
   have q795 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L u) 2
   have q796 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q797 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)) q796
   have q798 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q58 1
   have q799 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q797 q798
   have q800 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ q795 q799
   have q801 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q800
   have q802 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q801
   have q803 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 q2
   have q804 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (q2⁻¹)
   have q805 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q803 q804
   have q806 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q802 q805
   have q810 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q792
   have q811 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q793 q810
   have q812 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q777 q782
   have q813 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q53
   have q814 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q776 q813
   have q815 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q816 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
   have q817 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
   have q818 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q71
   have q819 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1000001 6
   have q820 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) (10 ^ 6)
   have q821 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1000000
   have q822 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 6
   have q823 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q824 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 5
   have q825 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q823 q824
   have q826 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q827 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q828 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q826 q827
   have q829 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q825 q828
   have q830 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q822 q829
   have q831 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q830
   have q832 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 999999 0
   have q833 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q831 q832
   have q834 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q821 q833
   have q835 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q836 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q834 q835
   have q837 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q820 q836
   have q838 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q819 q837
   have q839 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)) q838
   have q840 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 1.000001) _ _ q818 q839
   have q841 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q840 (@And.right _ _ (@ParamV.P_bounds u))
   have q842 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 100
   have q843 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q844 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q845 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q77
   have q846 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q4
   have q850 := fun (q1 : ¬rexp (-ParamV.L u ^ 2) ≤ 1 / q2) => have q807 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q806 q1 :); have q808 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q807 :);
     have q809 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q794 q808 :); have q847 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q401 q438 q474 q498 q575 q775 q55 q809 q811 q812 q814 q48
     (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q25 (@exp_pos _) q28) q815 q816 q817 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q841 q842 (@log_exp _) q843 q844
     (log_exp q77) (log_neg_eq_log q76) q845 (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q58 2) q846 (log_inv q2) OAI.NumberTheory.HeckeWeil.Money.DB.onePos :); have q848 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q65 q847 :);
     (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q56 q848 :)
   exact byContradiction q850)

private def address {n d : ℕ} (r : Xtor n ≃+ Xtor n) : GridV n d ↪ GridV n d where
  toFun x := ⟨r x, mem_gridV.mpr (by rw [← map_nsmul, GridV.val_killed, map_zero])⟩
  inj' _ _ h := Subtype.ext (r.injective (congrArg Subtype.val h))

set_option maxHeartbeats 4000000 in
/-- Small enough for arc bounds with per-level geometric shrinkage. -/
lemma tiny_le {u : ParamV} {l : ℕ} (hl : 2 ^ l ∣ u.D)
    {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ u.L) :
    exp (-u.L ^ 4) ≤ (s ^ (l+1))⁻¹ := by
  have hl' : (2:ℝ) ^ l ≤ u.D := by exact_mod_cast Nat.le_of_dvd u.D_pos hl
  rw [← exp_log (pow_pos (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hs
                              have q4 := fun (q1 : ¬0 < s) => OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q2 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1)
                              exact byContradiction q4) : 0 < s) _), log_pow]
  have h := Real.log_le_log (by positivity) hl'
  rw [log_pow] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Param.r u.base)
   let q3 := log q2
   let q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q3
   let q5 := log q4
   have q6 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 55751862996326557853839295681620903764951040000 q5
   have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q6
   let q8 := q4 ^ 4
   let q9 := log q8
   let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 q9
   let q11 := -q8
   let q12 := log q11
   let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 q12
   let q14 := q10 + (q13 + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q7
   let q16 : ℝ := Nat.cast u.base.t
   let q17 := q16 * log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
   let q18 := log q17
   let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 q18
   let q20 := log q16
   let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 q20
   let q22 := q19 + q21
   let q23 := q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q15
   let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log s)
   let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 3864719142905356990428139976649961048983566745599999999999999999999999999999999999999999999999999992701919237094691814966172683997446512914201427442868 1 + q25
   let q27 := q26 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472267745614279405103838136944078790644845739480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q28 := log (log s)
   let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 q28
   let q30 : ℝ := Nat.cast l + 1
   let q31 := log s * q30
   let q32 := log q31
   let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 q32
   let q34 := log q30
   let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 q34
   let q36 := log q3
   let q37 := OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 q36
   let q38 := q33 + (q35 + q37)
   let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log 1) + q29 + q38
   let q40 := q27 + q39
   have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q24
   let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
   let q43 := q42 + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764951040000 q5 + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   let q45 := q44 + q14 + q23
   have q46 := OAI.NumberTheory.HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 4 (q40 + (q43 + q14 + q23)) (q40 + q45) q5 q41
   have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 q14 _ q43 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 q10 _ _ q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 q9)))
   have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q47
   have q49 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q46 q48 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q9 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 4))
   have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 q12
   have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q50
   have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q51
   have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q52
   have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q53
   have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q54
   have q56 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_neg_eq_log q8)
   have q57 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q55 q56
   have q58 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q49 q57
   have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3864161624275393724849601583693144839945917644799999999999999999999999999999999999999999999999999992701919237094691814966172683997446512914201427442868 557518629963265578538392956816209037649100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q59
   have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472267745614279405103838136944078790644845739480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q60
   have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q61
   let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 q12
   let q64 := q10 + (q63 + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let q65 := q43 + q64
   let q66 := q65 + q23
   have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q62
   let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 3864161624275393724849601583693144839945917644799999999999999999999999999999999999999999999999999992701919237094691814966172683997446512914201427442868 1 + q25
   let q69 := q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472267745614279405103838136944078790644845739480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q70 := q69 + q39
   let q71 := q70 + q66
   have q72 := OAI.NumberTheory.HeckeWeil.Money.payScale 55751862996326557853839295681620903764910080000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q71 (q40 + q66) 1 q67
   have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 55751862996326557853839295681620903764910080000 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472267745614279405103838136944078790644845739480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q73
   have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q75
   have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q76
   have q78 := OAI.NumberTheory.HeckeWeil.Money.payScale 55751862996326557853839295681620903764910080000 1 q71
     (q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472267745614279405103838136944078790644845739480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q39 + q66)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q77
   have q79 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q72 q78 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 55751862996326557853839295681620903764910080000 55751862996326557853839295681620903764910080000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q80
   have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q81
   have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q82
   have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q83
   have q85 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q84 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 111503725992653115707678591363241807529820160000 97565760243571476244218767442836581588582400000 (log 1)
   have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q86
   have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q87
   have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q88
   have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q65 + (q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q89
   have q91 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   have q92 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 97565760243571476244218767442836581588582400000 _) q90 q91
   have q93 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q85 q92
   have q94 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q79 q93
   have q95 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q58 q94
   have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q96
   have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q97
   have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q98
   have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q99
   let q101 := q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 209069486236224591951897358806078389118402560000 (log 1) + q29 + q38)
   have q102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q100
   let q103 := q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q104 := OAI.NumberTheory.HeckeWeil.Money.payScale 55751862996326557853839295681620903764910080000 1 (q101 + (q65 + q103)) (q101 + (q65 + (q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000
     (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q102
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q105
   have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q106
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q107
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q108
   have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q109
   have q111 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 q110
   have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 55751862996326557853839295681620903764910080000 q43 _ q64 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 _ _ q42 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 55751862996326557853839295681620903764910080000 55751862996326557853839295681620903764910080000 _)))
   have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q112
   have q114 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q111 q113 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472156241888286751988130458352715548837315919320000 111503725992653115707678591363241807529820160000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q115
   have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q116
   let q118 := OAI.NumberTheory.HeckeWeil.Money.scale 153317623239898034098058063124457485353492480000 (log 1) + q29
   let q119 := q118 + q38
   have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q117
   let q121 := q42 + OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q64
   let q122 := q121 + q103
   have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q120
   let q124 := q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472156241888286751988130458352715548837315919320000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q125 := q124 + q119
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payScale 55751862996326557853839295681620903764910080000 2 (q125 + q122) (q69 + q119 + q122) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q123
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 55751862996326557853839295681620903764910080000 q118 _ q38 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 55751862996326557853839295681620903764910080000 _ _ q29 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 153317623239898034098058063124457485353492480000 55751862996326557853839295681620903764910080000 _)))
   have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q127
   have q129 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q126 q128
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q105
   have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q130
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q131
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q132
   have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q133
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q129 q134 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q136 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q114 q135
   let q137 := q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 55751862996326557853839295681620903764910080000 q43 _ q64 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 _ _ q42 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 55751862996326557853839295681620903764910080000 55751862996326557853839295681620903764910080000 _)))
   let q139 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q36
   let q140 := q35 + q139
   let q141 := q124 + (q118 + (q33 + q140))
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q138
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 q140 _ q33 q36
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 q139 q37 q35 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 55751862996326557853839295681620903764910080000 q36)))
   have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q143
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q121 + q137) _ q144
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q142 q145
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 55751862996326557853839295681620903764910080000 q43 _ q64 q5
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 55751862996326557853839295681620903764910080000 q42 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 55751862996326557853839295681620903764910080000 q5)))
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q147
   have q149 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hs
   have q150 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (ParamV.L u) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr s) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _))
   have q151 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q150 hs'
   have q152 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q149 q151
   have q153 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q152
   have q154 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q146 q148 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q153)
   have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13937965749081639463459823920405225941237760000 q32
   have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q140 _ q155
   have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q156
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q157
   let q159 := OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 q5 + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   let q160 := q159 + q64 + q137
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q158
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 q28
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 153317623239898034098058063124457485353492480000 (log 1)) _ q162
   let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q32
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q164 + q140) _ q163
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q165
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q166
   let q168 := OAI.NumberTheory.HeckeWeil.Money.scale 153317623239898034098058063124457485353492480000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 q28
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q168 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 q140 _ q164 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 q35 _ q139 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 q34)))
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q169
   have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q170
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q167 q171
   let q174 := rexp q31
   let q175 := log q174
   let q177 := log q174⁻¹
   let q178 := -q175
   let q181 := log (rexp q11)
   let q185 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q185 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31)
   let q187 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q8
   have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ q186
   let q189 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q181
   let q190 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q177 + q189
   have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q175 + q190) _ q188
   let q194 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q31
   let q195 := q185 + q194
   let q196 := q187 + q195
   have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q196 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q190 q175 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q175))
   have q198 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q197
   let q199 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q175
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q199 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q189 q177 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q177))
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q196 _ q200
   have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q185 q194 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11))
   let q204 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q177
   let q205 := q199 + (q204 + q189)
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q205 _ q203
   let q207 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q11 + q194
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q207 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q8)
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q205 _ q208
   have q210 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q209
   let q215 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
   have q216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q215 + q207) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q199 q181 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q189 q204 q181
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q181)))
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q215 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q185 q194 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11))
   let q218 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q181
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q199 + (q204 + q218)) _ q217
   have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q177
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q222
   have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q199 _ q223
   let q225 := q215 + q195
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q225 _ q224
   have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q225 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q190 q199 q181 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q218 q189 _ q181
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q181)))
   let q230 := q199 + q190
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q225 + q230)
   have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q195 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q8)
   have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q232
   have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q188
   let q236 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q31
   have q237 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q187 + (q185 + q236) + q230)
   have q244 := fun (q173 : q175 = q31) (q176 : q177 = q178) (q179 : q11 = q11) (q180 : q181 = q11) (q182 : q177 < q181) (q183 : 0 < q8) => have q192 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q173 :);
     have q193 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q175 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q175
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q175))) q191 q192 :); have q202 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q201 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q176) :);
     have q211 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q179 :); have q212 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q206 q210 q211 :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q202 q212 :);
     have q214 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q193 q213 :); have q220 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q180 :); have q221 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q216 q219 q220 :);
     have q228 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q226 q227 q182 :); have q229 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q221 q228 :);
     have q234 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q231 q233 q183 :); have q242 := (fun (q184 : q31 ≤ 0) => have q238 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q235 q237 q184 :);
     have q239 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q234 q238 :); have q240 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q229 q239 :); have q241 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q214 q240 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q241 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q242 :)
   have q245 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q11
   have q246 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L u) 4
   have q247 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
   have q248 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q247
   have q249 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 3
   have q250 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q248 q249
   have q251 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ q246 q250
   have q252 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q251
   have q253 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q252
   have q254 := OAI.NumberTheory.HeckeWeil.Money.Translate.nadd l 1
   have q255 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast l)
   have q256 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q257 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ 1 q255 q256
   have q258 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q254 q257
   have q259 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (log s)
   have q260 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q258 q259
   have q261 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q30 (log s)
   have q262 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q260 q261
   have q263 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q262
   have q264 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q253 q264
   have q269 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 4 q152
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 55751862996326557853839295681620903764910080000 q20
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q274
   let q276 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q20
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft 55751862996326557853839295681620903764910080000 (q19 + q276) q22 (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) q20 q275
   let q278 := q10 + (q63 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let q279 := q159 + q278
   have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q277
   let q281 := OAI.NumberTheory.HeckeWeil.Money.scale 27875931498163278926919647840810451882475520000 q34
   let q282 := q281 + q139
   let q283 := q168 + (q164 + q282)
   let q284 := q124 + q283
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q284 _ q280
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 55751862996326557853839295681620903764910080000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q63 _ q286
   have q288 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q287
   have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ q288
   have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q289
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q284 _ q290
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q285 q291
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 55751862996326557853839295681620903764910080000 55751862996326557853839295681620903764910080000 q18
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q293
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q294
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q295
   have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q284 _ q296
   let q299 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q4
   let q300 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q3
   let q302 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q16)
   have q309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q299 q300 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4))
   let q310 := OAI.NumberTheory.HeckeWeil.Money.scale 1 s + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q311 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q17
   let q312 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q302
   let q313 := q310 + (q311 + q312)
   have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q313 _ q309
   let q315 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
   let q316 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + (q300 + q315) + q313
   let q317 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + (q300 + q299)
   have q318 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q316 (q317 + q313) q4 q314
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q3
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q315 _ q319
   have q321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ q320
   have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q313 _ q321
   let q323 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q3
   let q324 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + (q323 + q315)
   have q325 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q316 (q324 + q313) q3 q322
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q324 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q310 q302 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q312 q311 q302
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q302)))
   have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q17
   let q330 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q302
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q330 _ q329
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q310 _ q331
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q324 _ q332
   have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 s)
   let q338 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q17 + q330
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q338 _ q337
   have q340 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q324 _ q339
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q323 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ q341
   let q343 := OAI.NumberTheory.HeckeWeil.Money.scale 0 s + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q338
   have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q343 _ q342
   have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
   let q347 := q323 + q299
   have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q347 _ q346
   have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q343 _ q348
   let q350 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q347
   have q351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q350 _ q339
   let q355 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q347
   let q356 := q310 + q338
   let q357 := q355 + q356
   have q358 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q357 (q350 + q356) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q350 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q347 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
   have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q310 _ q338 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q360 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q357 (q355 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 s + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q338))
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q359
   let q362 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q347
   have q363 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q357 (q362 + q356) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q355 _ q356 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q347 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q317 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q310 q302 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q330 q312 q311 q302
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q302)))
   have q373 := fun (q298 : q299 = q300) (q301 : q302 = q17) (q303 : s ≤ q4) (q304 : 1 ≤ s) (q305 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q306 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q307 : q3 ≤ q302) =>
     have q326 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q298 :); have q327 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q318 q325 q326 :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q301 :);
     have q335 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q328 q333 q334 :); have q336 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q327 q335 :);
     have q345 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q340 q344 q303 :); have q352 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q349 q351 q304 :);
     have q353 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q345 q352 :); have q354 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q336 q353 :); have q361 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q358 q360 q305 :);
     have q364 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q360 q363 q306 :); have q365 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q361 q364 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q317 q362 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q347 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q300 q323 q299 q3 q319))) q366 q307 :); have q371 := (fun
     (q308 : q17 ≤ 0) => have q368 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q17 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q356 q362 q17 q332)
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q308) q367 :); have q369 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q365 q368 :); have q370 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q354 q369 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q370 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q371 :)
   have q374 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q3
   have q375 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q17
   have q376 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q377 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q375 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q376)
   have q378 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q16 q376
   have q379 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q380 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q379 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q16 q16 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16)))
   have q381 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q380
   have q382 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q381 (Param.r_eq u.base)
   have q383 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q378 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q382)
   have q384 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q382
   have q385 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q383 q384
   have q386 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q373 q374 q377 q151 hs OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q385
   have q387 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q386
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q292 q297 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q387)
   have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 3864161624275393724849601583693144839945917644799999999999999999999999999999999999999999999999999992701905299128942733326709224173526107688260189682868 1
   have q394 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q393
   have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472156241888286751988130458352715548837315919320000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q394
   have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q395
   let q397 := OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 q18
   let q398 := q397 + q276
   let q399 := q279 + (q398 + (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _ q396
   let q401 := OAI.NumberTheory.HeckeWeil.Money.scale 13937965749081639463459823920405225941237760000 1 + q25
   let q402 := q401 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472156241888286751988130458352715548837315919320000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q283 + q399
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payScale 557518629963265578538392956816209037649100799999999999999999999999999999999999999999999999999999998947035824430665522049734414106698327469089624828 6931 q402 (q284 + q399) 1 q400
   have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472156241888286751988130458352715548837315919320000 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470358244306655220497344141066983274690896248280000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q404
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ q405
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q406
   have q408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _ q407
   let q409 := q401 + (OAI.NumberTheory.HeckeWeil.Money.scale 11150372599265311570767859136324180752982015999999999999999999999999999999999999999999999999999999978942514486194941972485474599419698823528212167600000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q283 + q399
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payScale 557518629963265578538392956816209037649100799999999999999999999999999999999999999999999999999999998947035824430665522049734414106698327469089624828 10000 q402 q409 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q408
   have q411 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q403 q410 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470617144742703347317885615003301661216900241110000 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989471897341452238625167588984416397162311311926490000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q412
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ q413
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q414
   have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _ q415
   let q417 := q401 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470617144742703347317885615003301661216900241110000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q283 + q399
   have q418 := OAI.NumberTheory.HeckeWeil.Money.payScale 557518629963265578538392956816209037649100799999999999999999999999999999999999999999999999999999998947189734145223862516758898441639716231131192649 10000 q417 q409 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q416
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 3864719142905356990428139976649961048983566745599999999999999999999999999999999999999999999999999992701919237094691814966172683997446512914201427442868 1
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q419
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470617144742703347317885615003301661216900241110000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q420
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q421
   have q423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _ q422
   let q424 := OAI.NumberTheory.HeckeWeil.Money.scale 3864719142905356990428139976649961048983566745599999999999999999999999999999999999999999999999999992701933175060440896605636143821366918140142665202868 1 + q25
   let q425 := q424 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470617144742703347317885615003301661216900241110000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q283 + q399
   have q426 := OAI.NumberTheory.HeckeWeil.Money.payScale 557518629963265578538392956816209037649100799999999999999999999999999999999999999999999999999999998947189734145223862516758898441639716231131192649 6932 q417 q425 1 q423
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q418 q426 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q428 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q411 q427
   have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470358244306655220497344141066983274690896248280000 258900436048126820541473936318386526003992830000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q429
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q424 _ q430
   have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q431
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _ q432
   let q434 := q424 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470358244306655220497344141066983274690896248280000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q283
   let q435 := q434 + q399
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payScale 13611294676837538538534984297270728458230000 19021 q435 q425 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q433
   have q437 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q96
   have q438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q437
   have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q438
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q439
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q434 _ q440
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payScale 13611294676837538538534984297270728458230000 4096 q435 (q434 + (q279 + (q398 + (OAI.NumberTheory.HeckeWeil.Money.scale 111503725992653115707678591363241807529820160000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q441
   have q443 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q436 q442 q443
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q397 _ q274
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q434 _ q447
   have q449 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q450 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q451 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q452 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q451 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q453 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q256 q452
   have q454 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q453 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q455 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q449 q454
   have q456 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q455
   have q457 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16
   have q458 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q456 q457
   have q459 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q458 (Param.t_big u.base)
   have q460 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) q459
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 _ _ q434 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 _ _ q279 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 _ _ q398 _ q81))) q448 q460
   have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log s)
   have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3864719142905356990428139976649961048983566745599999999999999999999999999999999999999999999999999992701933175060440896605636143821366918140142665202868 1) _ q462
   have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470358244306655220497344141066983274690896248280000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q463
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q464
   let q466 := q397 + q21 + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q467 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q279 + q466) _ q465
   have q468 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 55751862996326557853839295681620903764910080000 40960000 q5
   have q469 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q468
   have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q278 _ q469
   have q471 := OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q279 (q44 + q278) q466 q5 q470
   let q472 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log s)
   let q473 := OAI.NumberTheory.HeckeWeil.Money.scale 3864719142905356990428139976649961048983566745599999999999999999999999999999999999999999999999999992701933175060440896605636143821366918140142665202868 1 + q472
   let q474 := q473 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470358244306655220497344141066983274690896248280000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q475 := q474 + q283
   have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ q471
   have q477 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q149 q151
   have q478 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q467 q476 q477
   have q479 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q461 q478
   have q480 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q444 q479
   have q481 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q428 q480
   have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q50
   have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q482
   have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q483
   have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q466 _ q484
   have q486 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ q485
   let q487 := q44 + (q10 + (q13 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))))
   let q488 := q487 + q466
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q488 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 q283 _ q474 q32
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ q168 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 q164 q33 q282 q32 q155)))
   have q490 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q31
   have q498 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q230 q195 q175 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q199 q190 q175
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q175)))
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ q200
   have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q199 q181 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q218 q189 q204 q181
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q181)))
   let q505 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q11 + q194
   have q506 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q505 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q190 q199 q181 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q218 q189 _ q181
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q181)))
   have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)
   have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q508
   have q510 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q509
   have q517 := fun (q491 : q175 = q31) (q492 : q177 = q178) (q493 : q181 = q11) (q494 : q177 < q181) => have q496 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q491 :); have q497 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q230 _ q175 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q199 q190 q175 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q175)))
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q195 _ q31 q186) q496 :); have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q498 q499 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q492) :);
     have q501 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q497 q500 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q493 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q502
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q195 _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q185 _ q194 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11))) q503 :);
     have q507 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q177 q224) q506 q494 :); have q515 := (fun (q495 : q31 ≤ -q11) =>
     have q511 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q505 q230 q31 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q236 q194 _ q31
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31))) q510 q495 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q507 q511 :); have q513 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q504 q512 :);
     have q514 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q501 q513 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q514 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q515 :)
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3864719142905356990428139976649961048983566745599999999999999999999999999999999999999999999999999992701919237094691814966172683997446512914201427442868 13937965749081639463459823920405225941237760000 1
   have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q472 _ q521
   have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472142303922537670348666998528795143611374681560000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q522
   let q524 := q33 + q282
   let q525 := q168 + q524
   have q526 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q525 _ q523
   have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q488 _ q526
   have q528 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 _ _ q488 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 q118 q168 _ q28 q163))) q527
   have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989470358244306655220497344141066983274690896248280000 1784059615882449851322857461811868920478433280000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q529
   have q531 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q530
   have q532 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q525 _ q531
   have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q488 _ q532
   let q534 := q474 + q525 + q488
   have q535 := OAI.NumberTheory.HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 128 q534
     (q473 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472142303922537670348666998528795143611374681560000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q525 + q488) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q533
   have q536 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q535
   have q537 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q528 q536
   let q538 := OAI.NumberTheory.HeckeWeil.Money.scale 3864719142905356990428139976649961048983566745599999999999999999999999999999999999999999999999999992701919237094691814966172683997446512914201427442868 1 + q472 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472142303922537670348666998528795143611374681560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q539 := q118 + q524
   let q540 := q28 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q541 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 340282366920938463463374607431768211456 (q538 + q539 + q488) q534 q540 q537
   have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q488 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q538 _ q539 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q26 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q472 q25 _ _ q462)))
   have q543 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log s)
   have q551 := fun (q544 : 0 < q31) (q545 : 0 ≤ q30) => have q549 := (fun (q546 : log s ≤ 0) => have q547 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q546 q545 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q547 q544 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q549 :)
   have q552 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q258
   have q557 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q293
   have q558 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q557
   have q559 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q487 _ q558
   let q560 := q26 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472142303922537670348666998528795143611374681560000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q560 + q539) _ q559
   have q562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 q282 _ q33 q36
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 q139 q37 q281 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 55751862996326557853839295681620903764910080000 q36)))
   have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q560 _ q562
   let q564 := q487 + q23
   have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q564 _ q563
   have q566 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
   have q570 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q302) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17)
   have q571 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q570
   have q572 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q302
   let q573 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
   have q574 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q572
   have q575 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q574
   have q581 := fun (q567 : q302 = q17) (q568 : q302 ≤ q3) => have q576 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q571 q575 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q567) :); have q579 := (fun (q569 : q3 < q17) =>
     have q577 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q302 q3 q575 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q568)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q3 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q571 q569) :);
     have q578 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q576 q577 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q578 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q579 :)
   have q582 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q378 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q382)
   have q583 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q581 q377 q582
   have q584 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q566 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q386 q583
   have q585 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q561 q565 q584
   have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 97565760243571476244218767442836581588582400000 55751862996326557853839295681620903764910080000 (log 1)
   have q587 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q586
   let q588 := q33 + (q281 + q37)
   have q589 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q588 _ q587
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q560 _ q589
   have q591 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q564 _ q590
   have q592 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472142303922537670348666998528795143611374681560000 111503725992653115707678591363241807529820160000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q593 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q592
   have q594 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q593
   let q595 := OAI.NumberTheory.HeckeWeil.Money.scale 97565760243571476244218767442836581588582400000 (log 1) + q29
   let q596 := q595 + q588
   have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q594
   have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q564 _ q597
   let q599 := q26 + (OAI.NumberTheory.HeckeWeil.Money.scale 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472253807648530323464374677120158385418904501720000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q600 := q599 + q596
   have q601 := OAI.NumberTheory.HeckeWeil.Money.payScale 55751862996326557853839295681620903764910080000 2 (q560 + q596 + q564) (q600 + q564) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q598
   have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 _ q14 q44 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 _ _ q10 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 55751862996326557853839295681620903764910080000 _ _ q13 _ q286)))
   have q603 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q600 _ q602
   have q604 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q601 q603
   have q605 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q606 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q605 2
   have q612 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
   have q613 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q612
   have q619 := fun (q607 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q608 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q610 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q607 :); have q611 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q608 :); have q617 := (fun
     (q609 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q614 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q613 q609 :);
     have q615 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q611 q614 :); have q616 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q610 q615 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q616 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q617 :)
   have q620 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q619 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q621 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q606 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q620
   have q622 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q591 q604 q621
   have q623 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q595 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 13937965749081639463459823920405225941237760000 _ _ q33 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 q35 q281 q37 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237760000 13937965749081639463459823920405225941237760000 q34)))
   have q624 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q599 _ q623
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q624
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5575186299632655785383929568162090376491007999999999999999999999999999999999999999999999999999999989472253807648530323464374677120158385418904501720000 13937965749081639463459823920405225941237760000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 55751862996326557853839295681620903764910080000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q626
   have q628 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q627
   let q629 := q595 + q38
   have q630 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q629 _ q628
   have q631 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q630
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payScale 13937965749081639463459823920405225941237760000 1 (q599 + q629 + q45) (q27 + q629 + q45) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q631
   have q633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 q595 _ q38 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13937965749081639463459823920405225941237760000 _ _ q29 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 97565760243571476244218767442836581588582400000 13937965749081639463459823920405225941237760000 _)))
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q633
   have q635 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q632 q634
   have q636 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q30
   have q637 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) 1
   have q638 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q255
   have q639 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q638 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   have q645 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast l)
   have q646 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1) _ q645
   let q647 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q30
   let q648 := q647 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q649 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q648 _ q646
   have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6933 1 1
   let q651 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (Nat.cast l)
   have q652 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q651 _ q650
   have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q648 _ q652
   have q654 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q649 q653
   let q657 := OAI.NumberTheory.HeckeWeil.Money.scale 3 1 + q651 + q648
   have q658 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q657 (OAI.NumberTheory.HeckeWeil.Money.scale 6934 1 + q651 + q648) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q648 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q651 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 6931 _)))
   have q659 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q657 (OAI.NumberTheory.HeckeWeil.Money.scale 3 1 + q651 + (q647 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q648 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q647 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   let q662 := OAI.NumberTheory.HeckeWeil.Money.scale 6935 1 + q651 + q648
   have q663 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q657 q662 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q648 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q651 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 6932 _)))
   have q665 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1 + q651 + q648) q662 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q648 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q651 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6933 2 _)))
   have q672 := fun (q640 : q30 = q30) (q641 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (q642 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q643 : @LE.le ℝ _ (Nat.cast l) 0) =>
     have q655 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q640 :); have q656 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q30))) q654 q655 :); have q660 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q658 q659 q641 :);
     have q661 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q656 q660 :); have q664 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q659 q663 q642 :); have q670 := (fun
     (q644 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 < q30) => have q666 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q665 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q648 _ _ q30
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q647 _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q30))) q644 :); have q667 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q666
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q646) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q643) :);
     have q668 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q664 q667 :); have q669 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q661 q668 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q669 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q670 :)
   have q673 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q30
   let q675 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast l
   have q682 := fun (q674 : q675 ≤ 0) (q676 : 0 < log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q680 := (fun (q677 : @LT.lt ℝ _ 0 (Nat.cast l)) => have q678 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q676 q677 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q678 q674 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q680 :)
   let q685 := log (q2 ^ 100)
   let q686 := log (ParamV.P u)
   let q689 := log (ParamV.P u ^ 200000000)
   let q690 := log (Nat.cast (ParamV.D u))
   let q691 := OAI.NumberTheory.HeckeWeil.Money.scale 268435456 q686
   let q700 := q4 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999
   let q701 := log q700
   have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 150965591519740507438599217837889103476031488000000 q5
   let q729 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 q9
   let q730 := OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q729
   have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q730 _ q728
   let q732 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 q32
   let q733 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 q34
   let q734 := OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 q36
   let q735 := q732 + (q733 + q734)
   have q736 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q735 _ q731
   let q737 := OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log s)
   let q738 := q737 + OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670400000000000000000000000000000000000000000000000000000806683692980632213485278402671682614528241296543159 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q739 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 q28
   let q740 := OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994994508381729224797164081656263147671228642227535287 (log 1) + q739
   let q741 := OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q740
   let q742 := OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000037741397879935126859649804459472275869007872000000 1 + q738 + q741
   have q743 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q742 _ q736
   let q744 := log q675
   let q745 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 q744
   let q746 := OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q745
   let q747 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 q12 + q746
   let q748 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 (log q690)
   let q749 := OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 q18
   let q750 := q748 + q749
   let q751 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 (log (Nat.cast l)) + q750
   let q752 := OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 q20
   let q753 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 (log q686)
   let q754 := q752 + (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q753)
   let q755 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 q701
   let q756 := q755 + (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q757 := q754 + q756
   let q758 := q747 + q751 + q757
   have q759 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q758 _ q743
   let q760 := q735 + (q42 + q730)
   let q761 := q742 + q760
   let q762 := OAI.NumberTheory.HeckeWeil.Money.scale 150965591519740507438599217837889103476031488000000 q5 + q730
   let q763 := q735 + q762
   let q764 := q742 + q763
   have q765 := OAI.NumberTheory.HeckeWeil.Money.payScale 37741397879935126859649804459472275869007872000000 4 (q761 + q758) (q764 + q758) q5 q759
   have q766 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q735 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 q730 _ q42 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 q729 _ _ q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 q9)))
   have q767 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q742 _ q766
   have q768 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q758 _ q767
   have q770 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q757 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q747 _ q751 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 _ _ q746 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 q12)))
   have q771 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q761 _ q770
   have q773 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q738 _ q773
   have q775 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q741 _ q774
   have q776 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q760 _ q775
   let q777 := OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744000000 q12
   let q778 := q777 + q746
   let q779 := q778 + q751
   let q780 := q779 + q757
   have q781 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q776
   let q782 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 1 + q738
   let q783 := q782 + q741 + q760
   let q784 := q783 + q780
   have q785 := OAI.NumberTheory.HeckeWeil.Money.payScale 113224155898407500643822553728612368134636834992128 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q784 (q761 + q780) 1 q781
   have q786 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q760 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q741 _ q782 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 _ _ q740 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 113224155898407500643822553728612368134636834992128 113224155898407500643822553728612368134636834992128 _)))
   have q787 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q786
   have q788 := OAI.NumberTheory.HeckeWeil.Money.payScale 113224155898407500643822553728612368134636834992128 1 q784 (q782 + (OAI.NumberTheory.HeckeWeil.Money.scale 226448311796815001287645107457224736269273669984256
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q740) + q760 + q780)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q787
   have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 113224155898407500643822553728612368134636834992128 113224155898407500643822553728612368134636834992128 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q753 _ q792
   have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q752 _ q793
   have q795 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q756 _ q794
   have q796 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q779 _ q795
   have q797 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q783 _ q796
   have q799 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994994508381729224797164081656263147671228642227535287 264189709676750128147294911916697012138281541984256
     (log 1)
   have q800 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q739 _ q799
   have q801 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q800
   have q802 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q782 _ q801
   have q803 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q760 _ q802
   let q804 := OAI.NumberTheory.HeckeWeil.Money.scale 226448311796815001287645107457224736269273669984256 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q753
   let q805 := q752 + q804
   have q806 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q779 + (q805 + q756)) _ q803
   have q808 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q809 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q808
   have q810 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q755 _ q809
   have q811 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q805 _ q810
   have q812 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q779 _ q811
   let q813 := q782 + (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999995258698091405974925311376568179844683366923769519543
     (log 1) + q739))
   let q814 := q813 + q760
   have q815 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q814 _ q812
   let q816 := q779 + (q805 + (q755 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q817 := OAI.NumberTheory.HeckeWeil.Money.payScale 113224155898407500643822553728612368134636834992128 1 (q814 + q816)
     (q814 + (q779 + (q805 + (q755 + (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q815
   have q818 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q819 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q818
   have q820 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q755 _ q819
   have q821 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q805 _ q820
   have q822 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q779 _ q821
   have q823 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q814 _ q822
   have q824 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q817 q823
   have q825 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q735 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q730 _ q42 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 _ _ q729 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 113224155898407500643822553728612368134636834992128 113224155898407500643822553728612368134636834992128 _)))
   have q826 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ q825
   have q827 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q816 _ q826
   have q832 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670400000000000000000000000000000000000000000000000000000580235381183817212197633295214457878258967626558903 226448311796815001287645107457224736269273669984256
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q833 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q832
   have q834 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 1) _ q833
   let q835 := OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999995145473935507567424667554014451232315232286934527415
     (log 1) + q739)
   have q836 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q835 _ q834
   let q837 := q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 226448311796815001287645107457224736269273669984256 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q729)
   let q838 := q735 + q837
   have q839 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q838 _ q836
   have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q816 _ q839
   let q841 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 1 + (q737 + OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670400000000000000000000000000000000000000000000000000000580235381183817212197633295214457878258967626558903
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q842 := q841 + q835
   let q843 := q842 + q838
   have q844 := OAI.NumberTheory.HeckeWeil.Money.payScale 113224155898407500643822553728612368134636834992128 2 (q843 + q816) (q782 + q835 + q838 + q816) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q840
   have q845 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999995145473935507567424667554014451232315232286934527415 113224155898407500643822553728612368134636834992128
     (log 1)
   have q846 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q739 _ q845
   have q847 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q846
   have q848 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q782 _ q847
   have q849 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q838 _ q848
   have q850 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q816 _ q849
   have q851 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q844 q850
   have q852 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q818
   have q853 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q755 _ q852
   have q854 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q805 _ q853
   have q855 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q779 _ q854
   have q856 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q843 _ q855
   let q858 := q733 + q139
   let q859 := q732 + q858
   have q860 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q859 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q730 _ q42 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 _ _ q729 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 113224155898407500643822553728612368134636834992128 113224155898407500643822553728612368134636834992128 _)))
   have q861 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q842 _ q860
   let q862 := q779 + (q805 + (q755 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q863 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q862 _ q861
   have q864 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q837 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q858 _ q732 q36
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q139 q734 q733 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 113224155898407500643822553728612368134636834992128 q36)))
   have q865 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q842 _ q864
   have q866 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q862 _ q865
   have q867 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q863 q866
   have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q842 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 _ _ q859 q5
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 q42 _ q730 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 113224155898407500643822553728612368134636834992128 q5)))
   have q869 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q862 _ q868
   have q871 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 37741397879935126859649804459472275869007872000000 q701
   have q872 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q871
   have q873 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q805 _ q872
   have q874 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q779 _ q873
   let q875 := q842 + (q859 + (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 q5 + q730))
   have q876 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q875 _ q874
   let q877 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q701
   let q878 := q877 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q879 := q805 + q878
   let q880 := q779 + q879
   let q881 := q875 + q880
   have q882 := OAI.NumberTheory.HeckeWeil.Money.payScale 37741397879935126859649804459472275869007872 1000000 q881 (q875 + q862) q701 q876
   have q883 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q842 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741435621333006794776664109276735341283741007872 _ _ q859 q5
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741435621333006794776664109276735341283741007872 _ _ q730 q5
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 113224155898407500643822553728612368134636834992128 37741435621333006794776664109276735341283741007872 q5)))
   have q884 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q880 _ q883
   let q885 := OAI.NumberTheory.HeckeWeil.Money.scale 150965591519740507438599217837889103475920576000000 q5 + q730
   have q886 := OAI.NumberTheory.HeckeWeil.Money.payScale 37741397879935126859649804459472275869007872 1000001 q881 (q842 + (q859 + q885) + q880) q5 q884
   have q890 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q842 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 _ q859 q885 q32
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q164 q732 q858 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 37741397879935126859649804459472275869007872000000 q32)))
   have q891 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q880 _ q890
   have q892 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 q28
   have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999995145473935507567424667554014451232315232286934527415 (log 1)) _ q892
   have q894 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q893
   have q895 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q841 _ q894
   have q896 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q164 + q858 + q885) _ q895
   have q897 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q880 _ q896
   have q898 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q885 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 q858 _ q164 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q733 _ q139 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 q34)))
   let q899 := OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744000000 q28
   let q900 := OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999995145473935507567424667554014451232315232286934527415
     (log 1) + q899)
   let q901 := q841 + q900
   have q902 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q901 _ q898
   have q903 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q880 _ q902
   have q904 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q897 q903
   let q906 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast l))
   let q907 := q906 + q750
   have q908 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q907 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 _ q746 q777 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 _ _ q745 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994843542827950882169660609298075063027224997520543159 37741397879935126859649804459472275869007872000000 _)))
   have q909 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q879 _ q908
   let q910 := OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744000000 q34
   let q911 := q164 + (q910 + q139)
   let q912 := q911 + q885
   let q913 := q901 + q912
   have q914 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q913 _ q909
   have q915 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q778 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q906 _ q750 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 37741397879935126859649804459472275869007872000000 _))
   have q916 := OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 (q778 + q907) q779 q879 (log (Nat.cast l)) q915
   have q917 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q913 _ q916
   have q918 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q914 q917
   have q919 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 q744
   have q920 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994843542827950882169660609298075063027224997520543159 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q919
   have q921 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q777 _ q920
   have q922 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q907 _ q921
   have q923 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q879 _ q922
   have q924 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q913 _ q923
   let q926 := OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744000000 q744
   let q927 := q777 + (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994730318672052474669016786744346450659090360685551031 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q926)
   have q928 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q927 + q907) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 _ q805 q878 q20
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 q276 q752 q804 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 113224155898407500643822553728612368134636834992128 q20)))
   have q929 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q913 _ q928
   have q930 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994730318672052474669016786744346450659090360685551031 113224155898407500643822553728612368134636834992128
     (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q931 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q926 _ q930
   have q932 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q777 _ q931
   have q933 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q907 _ q932
   have q934 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q879 _ q933
   have q935 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q913 _ q934
   have q936 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q929 q935
   have q937 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q927 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q750 _ q906 q18
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q749 _ q748 q18
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 113224155898407500643822553728612368134636834992128 113224155898407500643822553728612368134636834992128 q18)))
   let q938 := q276 + q804
   let q939 := q938 + q878
   have q940 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q939 _ q937
   have q941 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q913 _ q940
   have q949 := fun (q942 : 0 < q675) (q943 : @LE.le ℝ _ 0 (Nat.cast l)) => have q947 := (fun (q944 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q945 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q944 q943 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q945 q942 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q947 :)
   have q958 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 525790202476467058043493358025374964426007626558903 1633354816768717551122656574273115524158061670400000000000000000000000000000000000000000000000000000054445178707350154154139937189082913832960000000000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q959 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q958
   have q960 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 1) _ q959
   have q961 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ q960
   have q962 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q912 _ q961
   let q963 := OAI.NumberTheory.HeckeWeil.Money.scale 226448311796815001287645107457224736269273669984256 q18
   let q964 := q906 + (q748 + q963)
   let q965 := q927 + q964
   let q966 := q965 + q939
   have q967 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q966 _ q962
   let q968 := q737 + OAI.NumberTheory.HeckeWeil.Money.scale 525790202476467058043493358025374964426007626558903 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q969 := OAI.NumberTheory.HeckeWeil.Money.scale 37741397879935126859649804459472275869007872000000 1 + q968 + q900 + q912 + q966
   have q970 := OAI.NumberTheory.HeckeWeil.Money.payScale 163335481676871755112265657427311552415806167040000000000000000000000000000000000000000000000000000005444517870735015415413993718908291383296000000 10000 q969 (q913 + q966) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q967
   have q971 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000037741397879935126859649804459472275869007872000000 1
   have q972 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q968 _ q971
   have q973 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ q972
   have q974 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q912 _ q973
   have q975 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q966 _ q974
   let q976 := OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1 + q968 + q900 + q912 + q966
   have q977 := OAI.NumberTheory.HeckeWeil.Money.payScale 163335481676871755112265657427311552415806167040000000000000000000000000000000000000000000000000000005444517870735015415413993718908291383296000000 6932 q969 q976 1 q975
   have q979 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 525790202476467058043493358025374964426007626558903 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q980 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q979
   have q981 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1) _ q980
   have q982 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ q981
   have q983 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q912 _ q982
   have q984 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q966 _ q983
   let q985 := OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1 + (q737 + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q900 + q912
   let q986 := q985 + q966
   have q987 := OAI.NumberTheory.HeckeWeil.Money.payScale 27642616186134643711870740656399503939120321043 19021 q986 q976 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q984
   have q988 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q965 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q878 _ q938 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 _ _ q877 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 _ _ _ _ q808)))
   have q989 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q985 _ q988
   let q990 := q877 + (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q991 := OAI.NumberTheory.HeckeWeil.Money.payScale 27642616186134643711870740656399503939120321043 4096 q986 (q985 + (q965 + (q938 + q990))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q989
   have q993 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q985 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 _ _ q965 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 _ q938 q990 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 _ q804 q276 _ q793)))
   have q994 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q965 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 _ q754 q990 q20
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 113224155898407500643822553728612368134636834992128 q276 q752 _ q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 113224155898407500643822553728612368134636834992128 q20)))
   have q995 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q985 _ q994
   have q999 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 110912000000 (log s)
   have q1000 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q999
   have q1001 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1) _ q1000
   have q1002 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ q1001
   have q1003 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q912 _ q1002
   let q1004 := q754 + q990
   let q1005 := q965 + q1004
   have q1006 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1005 _ q1003
   have q1007 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q911 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 110912000000 _ _ q730 q5
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 150965591519740507438599217837889103475920576000000 110912000000 q5))
   let q1008 := OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1 + (q472 + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1009 := q1008 + q900
   have q1010 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1009 _ q1007
   have q1011 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1005 _ q1010
   have q1013 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1004 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 _ q927 q964 q744
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 _ _ q777 q744 (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 q745 q926 _ q744 q919)))
   let q1014 := q911 + q762
   let q1015 := q1009 + q1014
   have q1016 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1015 _ q1013
   have q1017 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (q777 + (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994730318672052474669016786744346450659090360685551031 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q745)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 _ _ q906 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q748 _ q963 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 _)))
   have q1018 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1004 _ q1017
   have q1019 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1015 _ q1018
   have q1022 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994730318672052474669016786744346450659090360685551031 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1023 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q745 _ q1022
   have q1024 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q777 _ q1023
   let q1025 := OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744000000 (log q690)
   let q1026 := q906 + (q1025 + q963)
   have q1027 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1026 _ q1024
   have q1028 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1004 _ q1027
   have q1029 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1015 _ q1028
   have q1030 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999995145473935507567424667554014451232315232286934527415 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994730318672052474669016786744346450659090360685551031
     (log 1)
   have q1031 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q899 _ q1030
   have q1032 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1031
   have q1033 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1032
   have q1034 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1014 _ q1033
   let q1035 := q777 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q745)
   let q1036 := q1035 + q1026
   have q1037 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1036 + q1004) _ q1034
   have q1043 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 37741397879935126859649804459472275869007872000000 (log q686)
   have q1044 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1043
   have q1045 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q752 _ q1044
   have q1046 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q990 _ q1045
   have q1047 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1036 _ q1046
   let q1048 := q1008 + (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 3266709633537435102245313148546231048316123340799999999999999999999999999999999999999999999999999989875792607560042093684340758797682974322647620078446
     (log 1) + q899))
   let q1049 := q1048 + q1014
   have q1050 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1049 _ q1047
   have q1051 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q871
   let q1052 := q752 + (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q686))
   have q1053 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1052 _ q1051
   have q1054 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1036 _ q1053
   have q1055 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1049 _ q1054
   have q1058 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1035 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 _ _ q906 q18
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q749 q963 q1025 q18
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 113224155898407500643822553728612368134636834992128 113224155898407500643822553728612368134636834992128 q18)))
   let q1059 := q1052 + q756
   have q1060 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1059 _ q1058
   have q1061 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1049 _ q1060
   have q1062 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 _ _ q164 q36
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 113224155898407500643822553728612368134636834992128 q139 q734 q910 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 113224155898407500643822553728612368134636834992128 q36)))
   have q1063 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1048 _ q1062
   let q1064 := q906 + (q1025 + q749)
   let q1065 := q1035 + q1064 + q1059
   have q1066 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1065 _ q1063
   have q1068 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994994508381729224797164081656263147671228642227535287 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159
     (log 1)
   have q1069 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q899 _ q1068
   have q1070 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1069
   have q1071 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1070
   let q1072 := q910 + q734
   let q1073 := q164 + q1072 + q762
   have q1074 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1073 _ q1071
   have q1075 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1065 _ q1074
   have q1076 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1077 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q472 _ q1076
   have q1078 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1) _ q1077
   let q1079 := OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994994508381729224797164081656263147671228642227535287
     (log 1) + q899)
   have q1080 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1079 _ q1078
   have q1081 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1073 _ q1080
   have q1082 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1065 _ q1081
   let q1083 := OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1 + (q472 + OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1079
   let q1084 := q1083 + q1073
   have q1085 := OAI.NumberTheory.HeckeWeil.Money.payScale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159 1
     (q1008 + q1079 + q1073 + q1065) (q1084 + q1065) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1082
   have q1086 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1064 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159 _ q746 q777 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159 _ _ q745 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159 _)))
   have q1087 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1059 _ q1086
   have q1088 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1084 _ q1087
   have q1089 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1085 q1088
   have q1090 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q605 1
   have q1095 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1064 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 _ q777 q746 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 q12))
   have q1096 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1059 _ q1095
   have q1097 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1084 _ q1096
   have q1098 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1083 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 _ _ q762 q32
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q164 q732 q1072 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 37741397879935126859649804459472275869007872000000 q32)))
   let q1099 := q747 + q1064 + q1059
   have q1100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1099 _ q1098
   have q1102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994994508381729224797164081656263147671228642227535287 (log 1)) _ q892
   have q1103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 113224155898407500643822553728612368134636834992128
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1102
   let q1104 := q472 + OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999999712183154462513534555434073346986614327013008543159 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q1105 := OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000037741397879935126859649804459472275869007872000000 1 + q1104
   have q1106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1105 _ q1103
   let q1107 := q732 + q1072 + q762
   have q1108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1107 _ q1106
   have q1109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1099 _ q1108
   have q1110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1107 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q1105 _ q1079 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 _ _ q1104 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000037741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 _)))
   have q1111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1099 _ q1110
   have q1112 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1109 q1111
   have q1113 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999994881284225830817296520259102534535303094005392543159 4830898928631696238035174970812451311233007616000000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q472 _ q1113
   have q1115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1) _ q1114
   have q1116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1079 _ q1115
   have q1117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1107 _ q1116
   have q1118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1099 _ q1117
   let q1119 := q1083 + q1107 + q1099
   have q1120 := OAI.NumberTheory.HeckeWeil.Money.payScale 37741397879935126859649804459472275869007872000000 128 q1119
     (OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000075482795759870253719299608918944551738015744000000 1 + q1104 + q1079 + q1107 + q1099) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1118
   have q1121 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1120
   have q1122 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1112 q1121
   have q1123 := OAI.NumberTheory.HeckeWeil.Money.payScale 110912000000 340282366920938463463374607431768211456 (q1105 + q741 + q1107 + q1099) q1119 q540 q1122
   have q1124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1107 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 110912000000 q1105 _ q741 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 110912000000 q1104 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 110912000000 q472 q737 _ _ q999)))
   have q1125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1099 _ q1124
   have q1128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q747 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 q750 _ q906 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q748 q1025 q749 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 _)))
   have q1129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1059 _ q1128
   let q1130 := OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000037741397879935126859649804459472275869007872000000 1 + (q737 + OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999999712183154462513534555434073346986614327013008543159
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q741 + q1107
   have q1131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1130 _ q1129
   have q1132 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670399999999999999999999999999999999999999999999999999999712183154462513534555434073346986614327013008543159 1056759140638183552070194524865223724332220416000000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q1132
   have q1134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000037741397879935126859649804459472275869007872000000 1) _ q1133
   have q1135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q741 _ q1134
   have q1136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1107 _ q1135
   let q1137 := q747 + q907
   let q1138 := q1137 + q1059
   have q1139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1138 _ q1136
   let q1140 := OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000037741397879935126859649804459472275869007872000000 1 + (q737 + OAI.NumberTheory.HeckeWeil.Money.scale 1633354816768717551122656574273115524158061670400000000000000000000000000000000000000000000000000000768942295100697086625628598212210338659233424543159
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q741
   let q1141 := q1140 + q1107
   have q1142 := OAI.NumberTheory.HeckeWeil.Money.payScale 37741397879935126859649804459472275869007872000000 28 (q1130 + q1138) (q1141 + q1138) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1139
   have q1143 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1142 (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 q1138 _ q1141 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 q1059 q757 q1137 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q1052 q754 q756 _ q1045)))
   have q1144 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q690
   have q1145 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q686
   have q1146 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q1145 28
   have q1150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 37741397879935126859649804459472275869007872000000 _ q1072 q732 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q733 q910 q734 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 37741397879935126859649804459472275869007872000000 37741397879935126859649804459472275869007872000000 q34)))
   have q1151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1140 _ q1150
   let q1152 := q1137 + q757
   have q1153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1152 _ q1151
   have q1154 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1633354816768717551122656574273115524158061670400000000000000000000000000000000000000000000000000000768942295100697086625628598212210338659233424543159 37741397879935126859649804459472275869007872000000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q1154
   have q1156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1132241558984075006438225537286123681346368349921280000000000000000000000000000000000000000000000000037741397879935126859649804459472275869007872000000 1) _ q1155
   have q1157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q741 _ q1156
   have q1158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q763 _ q1157
   have q1159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1152 _ q1158
   have q1160 := OAI.NumberTheory.HeckeWeil.Money.payScale 37741397879935126859649804459472275869007872000000 1 (q1140 + q763 + q1152) (q764 + q1152) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1159
   have q1161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q747 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37741397879935126859649804459472275869007872000000 q906 _ q750 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 37741397879935126859649804459472275869007872000000 _))
   have q1162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q757 _ q1161
   have q1163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q764 _ q1162
   have q1164 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1160 q1163
   have q1165 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Nat.cast l)
   have q1166 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q1165 1
   have q1167 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q255
   have q1175 := fun (q1168 : 0 < q675) (q1169 : 0 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q1173 := (fun (q1170 : @LE.le ℝ _ (Nat.cast l) 0) =>
     have q1171 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q1169 q1170 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q1171 q1168 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1173 :)
   have q1187 := fun (q683 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → 0 < log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) → log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q684 : q685 = q300 → q302 = q17 → q302 ≤ q3 → q685 ≤ q686 → 0 < q17 → 0 < q686)
     (q687 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → 0 < log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) → 1 < OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (q688 : q689 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q686 → q685 = q300 → q302 = q17 → q302 ≤ q3 → q690 ≤ q689 → q685 ≤ q686 → 0 < q17 → q690 ≤ q691) (q692 : (q30 = q30) → (@LE.le ℝ _ 1 (Nat.cast l)) → q30 ≤ q651)
     (q693 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q540 ≤ log s) (q694 : q12 < q32) (q695 : q17 ≤ q3) (q696 : 0 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (q697 : q32 = q28 + q34)
     (q698 : q685 ≤ q686) (q699 : OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q701 = OAI.NumberTheory.HeckeWeil.Money.scale 1000001 q5) (q702 : q5 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + q36) (q703 : q690 ≤ q689)
     (q704 : q302 ≤ q3) (q705 : q302 = q17) (q706 : log s ≤ q5) (q707 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q20)
     (q708 : 0 < q16) (q709 : 0 < q30) (q710 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q711 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1)
     (q712 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     (q713 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q714 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q715 : log 1 = 0) (q716 : q686 ≤ q700) (q717 : q675 ≤ q690)
     (q718 : @LE.le ℝ _ 0 (Nat.cast l)) (q719 : q685 = q300) (q720 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q721 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q722 : q689 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q686) (q723 : q12 = q9) (q724 : q9 = OAI.NumberTheory.HeckeWeil.Money.scale 4 q5) (q725 : q30 = q30) (q726 : @LT.lt ℝ _ 0 1) =>
     have q769 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q765 q768 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q9 _ q724) :); have q772 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q768 q771
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q723) :); have q789 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q785 q788 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q721) :);
     have q790 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q772 q789 :); have q791 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q769 q790 :); have q798 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q787 q797
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q720) :); have q807 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 264189709676750128147294911916697012138281541984256 _) q806
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q715) :); have q828 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q824 q827 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q712) :);
     have q829 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q807 q828 :); have q830 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q798 q829 :); have q831 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q791 q830 :);
     have q857 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q851 q856 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q711) :); have q870 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q867 q869
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q5 _ q702) :); have q887 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q882 q886 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q699) :);
     have q888 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q870 q887 :); have q889 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q857 q888 :); have q905 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q891 q904
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q32 _ q697) :); have q978 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q970 q977 q713 :); have q992 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q987 q991 q710 :);
     have q996 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q993 q995 q707 :); have q997 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q992 q996 :); have q998 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q978 q997 :);
     have q1012 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1006 q1011 q706 :); have q1101 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1097 q1100 q694 :);
     have q1126 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1123 q1125 q693 :); have q1127 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1101 q1126 :); have q1185 := (fun (q727 : 0 < q675) =>
     have q925 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q918 q924 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q744 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q727)) :);
     have q950 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q949 q727 q718 :); have q951 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q708 q950 :); have q952 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q951 :);
     have q953 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q936 q941 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q952) :); have q954 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q925 q953 :);
     have q955 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q905 q954 :); have q956 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q889 q955 :); have q957 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q831 q956 :);
     have q1020 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q727 q717 :); have q1021 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1016 q1019 q1020 :);
     have q1038 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q605 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q950 (q683 q713 q950) :);
     have q1039 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1029 q1037 q1038 :); have q1040 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1021 q1039 :);
     have q1041 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1012 q1040 :); have q1042 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q998 q1041 :); have q1056 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _
     (q684 q719 q705 q704 q698 q951) q716 :); have q1057 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1050 q1055 q1056 :); have q1067 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1061 q1066
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q17 q18 q566 _ q3 q36 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q951 q695) :); have q1091 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1090 q726 (q687 q714 q950) :);
     have q1092 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1075 q1089 q1091 :); have q1093 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1067 q1092 :);
     have q1094 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1057 q1093 :); have q1147 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q727 q717 :);
     have q1148 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q1144 _ q691 _ q1146 q1147 (q688 q722 q719 q705 q704 q703 q698 q951) :); have q1149 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1131 q1143 q1148 :);
     have q1176 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1175 q727 q696 :); have q1177 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q1167 q1176 :);
     have q1178 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q636 _ q651 _ q1166 q709 (q692 q725 q1177) :); have q1179 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1153 q1164 q1178 :);
     have q1180 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1149 q1179 :); have q1181 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1127 q1180 :); have q1182 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1094 q1181 :);
     have q1183 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1042 q1182 :); have q1184 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q957 q1183 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1184 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1185 :)
   have q1196 := fun (q1188 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q1189 : 0 < log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q1191 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6932 _))) q1188 :); have q1194 := (fun (q1190 : 1 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q1192 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 6932 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6932 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 6932 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)) q1190) (@OAI.NumberTheory.HeckeWeil.Money.payLt 3067 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 3068 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 3068 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 3068 _)) q1189) :); have q1193 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1191 q1192 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1193 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1194 :)
   have q1197 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1196
   let q1204 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q686
   let q1205 := q312 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q685
   let q1206 := q311 + q1205
   let q1207 := q300 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q686
   have q1208 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q1204 + q1206) (q1207 + q1206) q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q300 _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q3)))
   have q1209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1204 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1205 _ q311 q685 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q312 q685
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q685)))
   have q1212 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q302
   have q1213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q685) _ q1212
   have q1214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q1213
   have q1215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1204 _ q1214
   have q1221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q312 q685 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q685))
   have q1222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1207 _ q1221
   let q1224 := q300 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q686
   have q1225 := OAI.NumberTheory.HeckeWeil.Money.payZero 100 (q1224 + (q573 + q1205))
   have q1226 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17
   have q1227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1205 _ q1226
   have q1228 := OAI.NumberTheory.HeckeWeil.Money.payRight 100 (q573 + q1205) q1206 q1224 q17 q1227
   have q1230 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q686
   have q1231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q300 _ q1230
   have q1232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1206 _ q1231
   have q1239 := fun (q1198 : q685 = q300) (q1199 : q302 = q17) (q1200 : q302 ≤ q3) (q1201 : q685 ≤ q686) (q1202 : 0 < q17) => have q1210 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1198 :);
     have q1211 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1208 q1209 q1210 :); have q1216 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1199 :); have q1217 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q1204 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q573 q311 _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17))) q1215 q1216 :);
     have q1218 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1215 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q1204 q1207 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q300 _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q3))) q1200 :); have q1219 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1217 q1218 :); have q1220 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1211 q1219 :);
     have q1223 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1222 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1207 _ _ q686 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q300 q686
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q686))) q1201 :); have q1229 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1225 q1228 q1202 :); have q1237 := (fun (q1203 : q686 ≤ 0) =>
     have q1233 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1232 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q1203 :); have q1234 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1229 q1233 :);
     have q1235 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1223 q1234 :); have q1236 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1220 q1235 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1236 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1237 :)
   have q1240 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1239
   have q1245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
   have q1246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1245
   have q1252 := fun (q1241 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1242 : 0 < log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q1244 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 10000 _))) q1241 :); have q1250 := (fun (q1243 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have q1247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 13862 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 13862 _))) q1246 q1243 :); have q1248 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1247 (@OAI.NumberTheory.HeckeWeil.Money.payLt 3861 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 3862 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 3862 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 3862 _)) q1242) :);
     have q1249 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1244 q1248 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1249 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1250 :)
   have q1253 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1252
   have q1262 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q689
   let q1263 := OAI.NumberTheory.HeckeWeil.Money.scale 68435456 q685
   have q1264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1263 _ q1262
   let q1265 := OAI.NumberTheory.HeckeWeil.Money.scale 6843545600 q302
   let q1266 := OAI.NumberTheory.HeckeWeil.Money.scale 6843545600 q17 + q1265
   have q1267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1266 _ q1264
   let q1268 := OAI.NumberTheory.HeckeWeil.Money.scale 6843545600 q3
   let q1269 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q690
   let q1270 := q1268 + (q1269 + q691)
   have q1271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1270 _ q1267
   have q1272 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 268435456 200000000 q686
   have q1273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1269 _ q1272
   have q1274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1268 _ q1273
   let q1275 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q689
   let q1276 := q1266 + (q1275 + q1263)
   have q1277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1276 _ q1274
   let q1278 := q1269 + OAI.NumberTheory.HeckeWeil.Money.scale 468435456 q686
   let q1279 := q1268 + q1278 + q1276
   have q1280 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 200000000 (q1270 + q1276) q1279 q686 q1277
   let q1283 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + q1278
   have q1284 := OAI.NumberTheory.HeckeWeil.Money.payScale 68435456 100 (q1283 + q1276) q1279 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 _ _ q1276 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 _ q1268 q1278 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6843545600 q3)))
   have q1285 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68435456 68435456 q685
   have q1286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1275 _ q1285
   have q1287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1266 _ q1286
   have q1288 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1283 _ q1287
   let q1292 := q1275 + OAI.NumberTheory.HeckeWeil.Money.scale 136870912 q685
   have q1293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1292 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 q573 _ q1265 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6843545600 q17))
   have q1294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1283 _ q1293
   have q1295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6843545600 6843545600 q302
   have q1296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q1295
   have q1297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1292 _ q1296
   have q1298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1283 _ q1297
   let q1304 := q573 + q1265
   have q1305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1304 + q1292) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q1278 q1268 q690 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q1269 _ q690
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q690)))
   have q1307 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 468435456 68435456 q686
   let q1308 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q690
   have q1309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1308 _ q1307
   have q1310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1268 _ q1309
   let q1311 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q689 + q1263
   have q1312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1304 + q1311) _ q1310
   have q1315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1311 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 q573 _ q1265 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6843545600 q17))
   let q1316 := q1268 + (q1308 + OAI.NumberTheory.HeckeWeil.Money.scale 536870912 q686)
   have q1317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1316 _ q1315
   let q1319 := q1266 + q1311
   have q1320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1319 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 268435456 _ _ q1268 q686 (@OAI.NumberTheory.HeckeWeil.Money.payRight 268435456 q691 _ q1308 q686
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 268435456 268435456 q686)))
   have q1321 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 268435456 (q1268 + (q1308 + q691) + q1319) (q1316 + q1319) q686 q1320
   have q1322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1319 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q1268 q690 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1308 q1269 q691 q690
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q690)))
   have q1329 := fun (q1254 : q689 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q686) (q1255 : q685 = q300) (q1256 : q302 = q17) (q1257 : q302 ≤ q3) (q1258 : q690 ≤ q689) (q1259 : q685 ≤ q686) (q1260 : 0 < q17) =>
     have q1281 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1254 :); have q1282 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1271 q1280 q1281 :); have q1289 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1255 :);
     have q1290 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1284 q1288 q1289 :); have q1291 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1282 q1290 :); have q1299 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1256 :);
     have q1300 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1294 q1298 q1299 :); have q1301 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1298 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 q1283 _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6843545600 _ q1268 q1278 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6843545600 q3))) q1257 :); have q1302 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1300 q1301 :);
     have q1303 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1291 q1302 :); have q1306 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1305 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q689
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1292 _ q1304 q689 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1275 _ _ q689 q1262))) q1258 :); have q1313 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 68435456 _ _ _ q685 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68435456 _ _ q1304 q685 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68435456 q1263 _ _ q685 q1285))) q1312 q1259 :);
     have q1314 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1306 q1313 :); have q1318 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 6843545600 _) q1317 q1260 :); have q1327 := (fun
     (q1261 : q691 < q690) => have q1323 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1321 q1322 q1261 :); have q1324 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1318 q1323 :);
     have q1325 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1314 q1324 :); have q1326 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1303 q1325 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1326 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1327 :)
   have q1330 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1329
   have q1334 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 (Nat.cast l)
   have q1335 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q647 _ q1334
   have q1336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q1335
   have q1337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 (Nat.cast l) + q647) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
   have q1338 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1336 q1337
   have q1342 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + (q651 + q647)) (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Nat.cast l) + q647))
     (Nat.cast l) (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q651 _ q647 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 _)))
   have q1348 := fun (q1331 : q30 = q30) (q1332 : @LE.le ℝ _ 1 (Nat.cast l)) => have q1339 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1331 :); have q1340 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q647 _ q651 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q30))) q1338 q1339 :);
     have q1341 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1337 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q647 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 _))) q1332 :); have q1346 := (fun (q1333 : q651 < q30) => have q1343 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1342 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q30
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q647 _ q651 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q30))) q1333 :); have q1344 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1341 q1343 :);
     have q1345 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1340 q1344 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1345 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1346 :)
   have q1349 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1348
   have q1359 := fun (q1350 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1351 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q1353 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q1350 :); have q1354 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q1351 :); have q1357 := (fun (q1352 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 0) => have q1355 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1354 (@OAI.NumberTheory.HeckeWeil.Money.payLt 9999 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q1352) :);
     have q1356 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1353 q1355 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1356 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1357 :)
   have q1360 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1359 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q1361 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q383
   have q1362 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q1363 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q1362 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 99))
   have q1364 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q1365 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1363 q1364
   have q1366 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1365 (@And.left _ _ (@ParamV.P_bounds u))
   have q1367 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1361 q1366
   have q1368 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 1000000 999999 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q152)
   have q1369 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (Nat.cast l) q376
   have q1370 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q1371 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 2 l
   have q1372 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q1373 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q1372 q255
   have q1374 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1371 q1373
   have q1375 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.D u))
   have q1376 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1374 q1375
   have q1377 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1376 hl'
   have q1378 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1369 q1377
   have q1379 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q1380 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q1381 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q1364 q1380
   have q1382 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q1383 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1381 q1382
   have q1384 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q1379 q1383
   have q1385 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q1375 q1384
   have q1386 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1385 (ParamV.D_real u)
   have q1387 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1386
   have q1388 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1378 q1387
   have q1389 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
   have q1390 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
   have q1391 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q686
   have q1392 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1000001 6
   have q1393 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) (10 ^ 6)
   have q1394 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1000000
   have q1395 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 6
   have q1396 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q1397 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 5
   have q1398 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q1396 q1397
   have q1399 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q1400 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q1401 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1399 q1400
   have q1402 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1398 q1401
   have q1403 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1395 q1402
   have q1404 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1403
   have q1405 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 999999 0
   have q1406 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1404 q1405
   have q1407 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1394 q1406
   have q1408 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q1409 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1407 q1408
   have q1410 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1393 q1409
   have q1411 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1392 q1410
   have q1412 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q1411
   have q1413 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 1.000001) _ _ q1391 q1412
   have q1414 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1413 (@And.right _ _ (@ParamV.P_bounds u))
   have q1415 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co log _ _ q1372
   have q1416 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q255 q1415
   have q1417 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast l) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1418 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1416 q1417
   have q1419 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q690
   have q1420 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1418 q1419
   have q1421 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1420 h
   have q1422 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 100
   have q1423 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1424 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q1433 := fun (q1426 : 0 < q17) (q1427 : 0 ≤ q16) => have q1431 := (fun (q1428 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q1429 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q1427 q1428 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q1429 q1426 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1431 :)
   have q1434 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q457
   have q1435 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1433 q386 q1434
   have q1445 := fun (q1 : ¬rexp (-ParamV.L u ^ 4) ≤ (rexp (Nat.cast (l + 1) * log s))⁻¹) => have q266 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q265 q1 :); have q267 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q266 :);
     have q268 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q174 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.invSame q174) (@exp_pos q31)) q267 :);
     have q270 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q244 (log_exp q31) (log_inv q174) q245 (log_exp q11) q268 q269 :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q270 :);
     have q272 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q271 :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q161 q172 q272 :); have q389 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q273 q388 :);
     have q390 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q154 q389 :); have q391 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q136 q390 :); have q392 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q95 q391 :);
     have q518 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q517 (log_exp q31) (log_inv q174) (log_exp q11) q268 :); have q519 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q11) _ _ _ q490 (OAI.NumberTheory.HeckeWeil.Money.DB.negGt _ q269) q518 :); have q520 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q486 q489 q519 :);
     have q553 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q551 q270 q552 :); have q554 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q543 128 q553 :);
     have q555 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q541 q542 q554 :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q520 q555 :);
     have q1425 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1187 q1197 q1240 q1253 q1330 q1349 q554 q519 q583 q1360 q271 q1367 q1368 q153 q1388 q582 q377 q477 q460 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q16
     (@exp_pos _) q459) q639 q443 q1389 q1390 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q1414 q1421 q638 q1422 (@log_exp _) q1423 q1424 (log_neg_eq_log q8)
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 4) q673 OAI.NumberTheory.HeckeWeil.Money.DB.onePos :); have q1436 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q682 q1425 q1435 :);
     have q1437 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q672 q673 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q1436 :);
     have q1438 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q636 _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q637 q639 q1437 :); have q1439 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q625 q635 q1438 :);
     have q1440 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q622 q1439 :); have q1441 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q585 q1440 :); have q1442 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q556 q1441 :);
     have q1443 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q481 q1442 :); have q1444 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q392 q1443 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1444 :)
   exact byContradiction q1445)

variable [ArchTorusKit] {X : AV} [X.Algebraic]

/-- Setup scale sufficiently large in terms of fixed geometry. -/
structure Room (A : DynData X) : Prop where
  ambient : (Fintype.card X.ι : ℝ) ≤ A.u.L
  metric : 4 * X.torConst ^ 2 * (8 * (Fintype.card X.ι + 1 : ℝ)) ≤ A.u.L

lemma room (X : AV) [X.Algebraic] : ∀ᶠ A in large X, Room A := by
  exact ((eventually_ge_L X _).and (eventually_ge_L X _)).mono fun _ h => ⟨h.1,h.2⟩

variable {A : DynData X} (hrm : Room A)

/-- Site array of the full grid at an embedding. -/
def config (hrm : Room A) (v : Arch A.K) :
    ArrayData X (A.u.Grid A.u.D) (2*A.u.dim) where
  e := A.arch v
  L := A.u.L
  pt x := (A.torus 1).symm x
  pos x := A.lens v x
  large := by (set_option backward.isDefEq.respectTransparency false in
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
               let q3 := A.u.base
               let q4 := log (Nat.cast (Param.r q3))
               have q5 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
               have q6 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q5 2
               have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
               have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q12
               have q19 := fun (q7 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q8 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q10 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _)))
                 (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q7 :);
                 have q11 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q8 :); have q17 := (fun (q9 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                 have q14 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q13 q9 :); have q15 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q11 q14 :); have q16 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q10 q15 :);
                 (OAI.NumberTheory.HeckeWeil.Money.crash _ q16 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q17 :)
               have q20 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q19 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
               have q21 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q6 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q20
               have q22 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
               have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
               have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
               have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
               have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
               have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q23 q26
               have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
               have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q22 q28
               have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q29
               let q31 : ℝ := Nat.cast q3.t
               have q32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q31
               have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q30 q32
               have q34 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q33 (Param.t_big q3)
               have q35 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q34
               have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q21 q35
               let q38 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q31)
               let q39 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q31
               have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q38) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q39)
               have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q42
               have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q39) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q38)
               have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q44
               have q51 := fun (q37 : q38 = q39) (q40 : q38 ≤ q4) => have q46 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q45 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q37) :); have q49 := (fun (q41 : q4 < q39) =>
                 have q47 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q38 q4 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q40) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q43 q41) :); have q48 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q46 q47 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q48 :) :);
                 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q49 :)
               have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q31 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
               have q53 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
               have q54 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q52 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q53)
               have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q31 q53
               have q56 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q3))
               have q57 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q3.t
               have q58 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q57 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q31 q31 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q32))
               have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q56 q58
               have q60 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q59 (Param.r_eq q3)
               have q61 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q55 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q60)
               have q62 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q51 q54 q61
               have q63 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q36 q62
               let q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q4
               have q67 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q4
               have q72 := fun (q64 : q65 ≤ 0) => have q70 := (fun (q66 : 0 < q4) => have q68 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q67 q66 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q68 q64 :) :);
                 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q70 :)
               let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q65
               let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4
               let q81 := log q31
               have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
               have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q90
               let q92 := log q4
               let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q92
               let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log 1) + q93
               let q95 := OAI.NumberTheory.HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q94
               have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q91
               let q97 := log q65
               let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q97
               let q99 := q98 + (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
               let q100 := log q39
               let q101 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q100
               let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q81 + OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (rexp
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
               let q103 := q101 + q102
               let q104 := q99 + q103
               have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q96
               let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q95
               let q107 := q106 + q104
               let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q95
               have q109 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q107 (q108 + q104) 1 q105
               have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
               have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1) _ q110
               have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q111
               have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q112
               have q114 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 1 q107
                 (OAI.NumberTheory.HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q95 + q104)
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q113
               have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q102 _ q101 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 _)))
               have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q116
               have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 (log 1)
               have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q120
               have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q94 (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log 1) + q93)
                 (OAI.NumberTheory.HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (log 1) q121
               have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                 (OAI.NumberTheory.HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q122
               let q124 := q101 + (OAI.NumberTheory.HeckeWeil.Money.scale 5000 q81 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (rexp
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
               let q125 := q99 + q124
               have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q123
               have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
               have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q128
               have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ q129
               have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q124 _ q130
               let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q92
               let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q132
               let q134 := OAI.NumberTheory.HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q133
               have q135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q131
               have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q92
               have q137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log 1)) _ q136
               have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q137
               have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                 (OAI.NumberTheory.HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q138
               have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q139
               have q141 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q135 q140
               have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q97
               have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q142
               have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q124 _ q143
               have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q144
               have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
               have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q147
               let q149 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q97
               have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q148
               let q151 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q81 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (rexp
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
               have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q101 + q151) _ q150
               have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q152
               have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q151 _ q101 q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ q81
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q81)))
               have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q154
               have q156 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q153 q155
               let q157 := q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
               have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q101 _ q151 q100 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q100))
               have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q158
               have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1
               have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q165
               have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q166
               let q168 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q100
               let q169 := q157 + (q168 + q151)
               have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q169 _ q167
               let q171 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q133 + q169
               have q172 := OAI.NumberTheory.HeckeWeil.Money.payScale 49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 6931 q171 (q134 + q169) 1 q170
               have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
               have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q173
               have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q174
               have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q169 _ q175
               let q177 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999861370000
                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q132) + q169
               have q178 := OAI.NumberTheory.HeckeWeil.Money.payScale 49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 10000 q171 q177 (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q176
               have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
               have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q180
               have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q181
               have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q169 _ q182
               let q184 := OAI.NumberTheory.HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q132
               let q185 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q184 + q169
               have q186 := OAI.NumberTheory.HeckeWeil.Money.payScale 49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 10000 q185 q177 (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q183
               have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1
               have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q187
               have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q184 _ q188
               have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q169 _ q189
               let q191 := OAI.NumberTheory.HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q184
               have q192 := OAI.NumberTheory.HeckeWeil.Money.payScale 49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 6932 q185 (q191 + q169) 1 q190
               have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q151 q168 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 _)))
               have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _ q194
               have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q102 q168 q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ q81
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q81)))
               have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _ q196
               have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q128
               have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ q201
               have q203 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q168 + q102) _ q202
               have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _ q203
               have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q100
               have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q207
               let q209 := q98 + (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
               have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q209 _ q208
               have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _ q210
               have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 10000 (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
               have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q213
               have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                 (OAI.NumberTheory.HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q214
               let q216 := q209 + q103
               have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q216 _ q215
               have q218 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2
                 (OAI.NumberTheory.HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5000
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q94) + q216) (q108 + q216) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q217
               have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q147
               have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ q219
               have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q220
               have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q221
               have q223 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q218 q222
               have q231 := fun (q73 : q74 = q75 → q38 = q39 → q4 ≤ q38 → 0 < q65 → 0 < q39) (q76 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q77 : q39 ≤ q4) (q78 : q4 ≤ q38) (q79 : q38 = q39) (q80 : log (rexp
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q81) (q82 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q83 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q84 : log 1 = 0) (q85 : q65 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) (q86 : log (rexp
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                 (q87 : OAI.NumberTheory.HeckeWeil.Money.scale 1
                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                 (q88 : q74 = q75) => have q115 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q109 q114 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q87) :);
                 have q118 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q117 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q86) :); have q119 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q115 q118 :);
                 have q127 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 5000 _) q126 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q84) :);
                 have q179 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q172 q178 q83 :); have q193 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q186 q192 q82 :);
                 have q198 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q195 q197 q80 :); have q199 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q193 q198 :);
                 have q200 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q179 q199 :); have q224 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q94 _ _ _ q121))) q223 q76 :); have q229 := (fun (q89 : 0 < q65) =>
                 have q146 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q145 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q97 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q4 q89)) :);
                 have q160 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q73 q88 q79 q78 q89) :); have q161 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q156 q159 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q160) :);
                 have q162 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q146 q161 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q127 q162 :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q119 q163 :);
                 have q205 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q89 q85 :); have q206 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ q191 q97
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q157 _ q97 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q98 q149 _ q97 q142))) q204 q205 :); have q212 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q211
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q191 _ _ q92 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q184 _ _ q92 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q132 _ _ q92 q137)))
                 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q39 q100 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q39) _ q4 q92 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) (q73 q88 q79 q78 q89) q77) :);
                 have q225 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q212 q224 :); have q226 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q206 q225 :); have q227 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q200 q226 :);
                 have q228 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q164 q227 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q228 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q229 :)
               let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q65
               let q238 := q75 + q237
               let q239 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q39
               let q240 := q239 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q38
               let q241 := q238 + q240
               have q242 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q241 (q75 + q74 + q240) q65 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q65 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q74 q75 q65
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q65)))
               let q243 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q237
               have q244 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q241 (q243 + q240) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q238 _ q240 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q75 _ q237 q4
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4)))
               have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q38
               have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q248
               have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q249
               have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q39
               let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q38
               have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q252 _ q251
               have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q253
               let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q39
               have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q257 + q252) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q75 _ q237 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4))
               have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q257 _ q248
               have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q238 _ q259
               have q268 := fun (q232 : q74 = q75) (q233 : q38 = q39) (q234 : q4 ≤ q38) (q235 : 0 < q65) => have q245 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q232 :);
                 have q246 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q242 q244 q245 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q233 :);
                 have q255 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q250 q254 q247 :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q246 q255 :);
                 have q261 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q258 q260 q234 :); have q262 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q241)
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q238 _ q240 q65 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q237 q74 q75 q65 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q65))) q235 :); have q266 := (fun
                 (q236 : q39 ≤ 0) => have q263 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ q241 q241 q39 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q240 _ q238 q39
                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q239 q257 _ q39 q251)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 q241) q236) q262 :); have q264 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q261 q263 :);
                 have q265 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q256 q264 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q265 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q266 :)
               have q269 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q268
               have q270 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
               have q271 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (ParamV.L A.u) _ _ q270 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q65 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q270) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _))
               have q274 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
               have q275 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q4
               have q279 := fun (q1 : ¬100 ≤ ParamV.L A.u) => have q272 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q271 q1 :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q272 :);
                 have q276 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q231 q269 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q6 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q20) q62 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q55
                 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q60)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q60)) q54 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q31
                 (@exp_pos _) q34) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q273 (@log_exp _) q274 q275 :);
                 have q277 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q72 q276 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q63 q277 :)
               exact byContradiction q279)
  ambient := hrm.ambient
  many := by exact many A.u
  sep x y h := by
    let f := address (d := A.u.D) (A.lens v)
    have bound := sep A.u (f.injective.ne h)
    exact bound
  metric x y := by
    let p (g : A.u.Grid A.u.D) := (A.torus 1).symm g
    let c := X.chord (.inf (A.arch v)) (p x) (p y)
    have h : dist (A.lens v x) (A.lens v y) ≤ X.torConst * c :=
      A.torus_dist_le (A.arch v) (p x) (p y)
    rw [div_le_div_iff₀ A.u.L_pos (by positivity)]
    calc
      _ ≤ 4 * (X.torConst * c)^2 * (8 * (Fintype.card X.ι + 1 : ℝ)) := by gcongr
      _ = c^2 * (4 * X.torConst^2 * (8 * (Fintype.card X.ι + 1 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrm.metric (sq_nonneg _)

variable {d j D N k : ℕ} {ε τ R : ℝ} {ι σ : Type} [Fintype ι] [DecidableEq ι] [Finite σ]

/-- Pairing samples in this configuration gives localization in the sense of `Raw`. -/
lemma localized
    {q : Rows ι (A.u.Grid d) σ}
    (sc : Scale X (2*A.u.dim) q A.u.L D N k ε τ R)
    (rev : ι → ℕ) (hr : ∀ i j, q.idx i ≤ q.idx j → rev j ≤ rev i)
    (V : Matrix ι ι ℂ) (t : Xtor A.u.dim)
    (f : ι → X → ℂ) (hf : ∀ j, f j ∈ X.forms D)
    (p : Fin k → MvPowerSeries σ ℂ) (ix : ι → Fin k)
    (B T : ∀ v, (config hrm v).Sample (A.u.Grid d) σ)
    (hs : ∀ v i j, (B v).read q D (p (ix j)) (f j) i = if i = j then 1 else 0)
    (ht : ∀ v i j, (T v).read q D (p (ix j)) (f j) i = V i j)
    (hB : ∀ v g, ((B v).point g).val = g.val)
    (hT : ∀ v g, ((T v).point g).val = g.val + t) :
    Raw.Localized A.arena j rev q.site t ε τ R V := by
  intro v
  refine ⟨(config hrm v).e, A.arch_apply v, ?_⟩
  intro a ha hV
  let W (x y : ι) := exp (((j : ℝ) + rev y - rev x) * a)
  have hw : q.Weights W := by
    intro x y h z
    have : (rev x : ℝ) ≤ rev y := Nat.cast_le.mpr (hr _ _ h)
    unfold W
    constructor <;> gcongr
  obtain ⟨l,F,near,rank,bound⟩ := ArrayData.localize (config hrm v).cutoff sc V W hw hV
    (B v) (T v) f hf p ix (hs v) (ht v)
  let addr := address (d := A.u.D) (A.lens v)
  refine ⟨fun g => addr (l ((B v).point g)), fun g => addr (l ((T v).point g)),
    ?_,?_,?_,F,rank,?_⟩
  · intro ht0
    funext g
    rw [show (B v).point g = (T v).point g from Subtype.ext (by rw [hB, hT, ht0, add_zero])]
  · intro g
    rw [← hB v g]
    exact near _
  · intro g
    rw [← hT v g]
    exact near _
  · intro x y
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rw [exp_sub, div_eq_mul_inv, ← exp_neg]
    exact bound x y

end SAV.MX.Loc
