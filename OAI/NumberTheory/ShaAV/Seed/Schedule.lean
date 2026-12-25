-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Base

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness Real

variable (u : ParamV)

/-- Packet order for a switch. -/
def ordSw : ℕ := Param.pow2Aux ((29900 + 30000 * u.dim) * u.t)

/-- Hypersurface degree. -/
def ell : ℕ := ordSw u * u.r ^ 100

lemma ell_ordSw :
    (ell u : ℝ) = ordSw u * u.X ^ 100 := by
  rw [ell, Nat.cast_mul, Nat.cast_pow]; rfl

lemma ell_eq : (ell u : ℝ) = u.P ^ 300 := by
  have e : ordSw u = u.r ^ (29900 + 30000 * u.dim) := by
    rw [u.r_eq, ← pow_mul, Nat.mul_comm]
    exact (Param.pow2Aux _).2
  rw [ell_ordSw, e, Nat.cast_pow, u.P_eq, ← pow_mul]
  change u.X ^ _ * _ = _
  rw [← pow_add]
  congr 1
  ring


lemma ordSw_pos : 0 < ordSw u := by (set_option backward.isDefEq.respectTransparency false in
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
                                     have q17 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q16
                                     have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
                                     have q19 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                                     have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                                     have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q13 q20
                                     have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                                     have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22
                                     have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q19 q23
                                     have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q18 q24
                                     have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q25 (ell_eq u)
                                     have q27 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q17 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q26)
                                     have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ordSw u))
                                     have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q28 q12
                                     have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast (ordSw u)) ((Nat.cast (Param.r u.base) ^ 100 : ℝ) :)
                                     have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q29 q30
                                     have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q18 q31
                                     have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q32 (ell_ordSw u)
                                     have q34 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q33
                                     have q35 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q27 q34
                                     have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                     have q37 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero q28
                                     have q42 := fun (q1 : ¬0 < ordSw u) => have q38 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q37 q1 :); have q39 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q38 :);
                                       have q40 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q36 q39 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q35 q40 :)
                                     exact Classical.byContradiction q42)

lemma ordSw_le : ordSw u ≤ ell u := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : ℝ := Nat.cast (Param.r u.base)
                                        let q3 := log q2
                                        let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3
                                        let q5 : ℝ := Nat.cast u.base.t
                                        let q6 := q2 ^ 100
                                        let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q6)
                                        let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5) + q7
                                        let q9 : ℝ := Nat.cast (ordSw u)
                                        let q10 := q6 * q9
                                        let q11 := log q10
                                        let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11
                                        let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                        let q14 := q12 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q9) + q13)
                                        let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q3 + q8
                                        have q16 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q4 + q8 + q14) (q15 + q14) q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 _)))
                                        have q17 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q8 _ q4 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q7 _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
                                        have q18 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 100
                                        have q19 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q16 q17 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q18)
                                        have q20 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                                        have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log q6)) _ q20
                                        have q22 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q4 _ q21
                                        have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q22
                                        let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                                        let q25 := q4 + (q24 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log q6))
                                        have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5) :)
                                        have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q9)) _ q26
                                        have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q27
                                        have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ q28
                                        have q30 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ q5 _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)
                                          (@OAI.NumberTheory.HeckeWeil.Money.relax _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                                        have q31 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q23 q29 q30
                                        have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q12 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q9) + OAI.NumberTheory.HeckeWeil.Money.scale 200 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q4 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q7 _ q24 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
                                        have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log q9)
                                        have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q33
                                        have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q34
                                        have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ q35
                                        have q37 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q32 q36
                                        have q38 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                        have q39 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q5 q38
                                        have q40 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                        have q41 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q40 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)))
                                        have q42 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q41
                                        have q43 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q42 (Param.r_eq u.base)
                                        have q44 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q39 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q43)
                                        have q45 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q44
                                        let q46 : ℝ := Nat.cast (ell u)
                                        have q47 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q46
                                        have q48 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q47
                                        have q49 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) q47
                                        have q58 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q39 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q43)
                                        have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q9)) _ q26
                                        have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q11) _ q59
                                        have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q4 + (q24 + q7)) _ q60
                                        have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q3
                                        have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q24 + q7) _ q62
                                        have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q9) + q13)) _ q63
                                        have q65 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q61 q64 q58
                                        have q75 := fun (q66 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                          (q67 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                          have q69 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q66 :); have q70 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q67 :); have q73 := (fun (q68 : log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q71 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q70 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q68) :);
                                          have q72 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q69 q71 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q72 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q73 :)
                                        have q76 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q75 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                        have q77 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                        have q78 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                        have q79 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                        have q80 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                        have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q80 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                        have q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q78 q81
                                        have q83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q82 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                        have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q77 q83
                                        have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q84
                                        have q86 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q85 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
                                        have q87 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q86 (Param.t_big u.base)
                                        have q88 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q87
                                        have q89 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q76 q88
                                        have q90 := OAI.NumberTheory.HeckeWeil.Money.payZero 100
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 100 q3 + (q24 + q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q9) + q13)))
                                        have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q3) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q24 _ q7 _ q20)
                                        have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q9) + q13)) _ q91
                                        have q93 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q90 q92 q89
                                        have q94 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q10
                                        let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q9
                                        let q101 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q100
                                        have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
                                          (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q10)
                                        have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q46) _ q102
                                        have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q103
                                        let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q100
                                        let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q10
                                        let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q46 + (q107 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q109 := q106 + q108
                                        have q110 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q109 (q101 + q108) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q101 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q100 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 6931 _)))
                                        have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q111
                                        have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q46) _ q112
                                        have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q113
                                        have q115 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q109 (q106 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q46 + (q107 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q114
                                        have q118 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q109 (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1 + q100 + q108) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q106 _ q108 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 6932 _)))
                                        have q120 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q108 q101 q46 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q46
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q46))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q101 _ q108 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q100 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 1 _)))
                                        have q128 := fun (q95 : q46 = q10) (q96 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                          (q97 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q98 : q46 + 1 ≤ q9) =>
                                          have q105 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q104 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q101 q46 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q46
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q46))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q95) :); have q116 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q110 q115 q96 :);
                                          have q117 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q105 q116 :); have q119 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q115 q118 q97 :);
                                          have q121 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q101 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q100 _ _ q9
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9))) q98 :); have q126 := (fun (q99 : q9 < q10) => have q122 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q101 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q100 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9))) q104 q99 :);
                                          have q123 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q121 q122 :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q119 q123 :);
                                          have q125 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q117 q124 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q125 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q126 :)
                                        have q129 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                        have q130 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q129 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 99))
                                        have q131 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) q130
                                        have q132 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q9 q6
                                        have q133 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q131 q132
                                        have q134 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q47 q133
                                        have q135 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q134 (ell_ordSw u)
                                        have q143 := fun (q1 : ¬ordSw u ≤ ell u) => have q50 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q49 q1 :); have q51 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q50 :);
                                          have q52 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q48 q51 :); have q53 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q45 q52 :);
                                          have q54 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q53 :); have q55 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q11
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q12 _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q54) :);
                                          have q56 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q31 q55 :); have q57 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q19 q56 :);
                                          have q136 := (OAI.NumberTheory.HeckeWeil.Money.Translate.n_gap _ _ _ _ q47 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) q51 :);
                                          have q137 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q128 q135 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q136 :);
                                          have q138 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q94 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) q53 q137 :);
                                          have q139 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q15 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q12 _ _ q11
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q14 q15 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q12 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q13 _ q33))) q138 :); have q140 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q93 q139 :);
                                          have q141 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q65 q140 :); have q142 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q57 q141 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q142 :)
                                        exact Classical.byContradiction q143)

lemma ell_pos : 0 < ell u := by (set_option backward.isDefEq.respectTransparency false in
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
                                 have q17 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q16
                                 have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
                                 have q19 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                                 have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                                 have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q13 q20
                                 have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                                 have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22
                                 have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q19 q23
                                 have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q18 q24
                                 have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q25 (ell_eq u)
                                 have q27 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q17 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q26)
                                 have q28 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero q18
                                 have q32 := fun (q1 : ¬0 < ell u) => have q29 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q28 q1 :); have q30 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q29 :);
                                   (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q27 q30 :)
                                 exact Classical.byContradiction q32)

lemma cost_identity : u.P * ((ordSw u : ℝ) / ell u) ^ (u.dim + 1) = 1 := by
  have ho : (ordSw u : ℝ) ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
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
                                     have q17 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q16
                                     have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
                                     have q19 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                                     have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                                     have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q13 q20
                                     have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                                     have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22
                                     have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q19 q23
                                     have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q18 q24
                                     have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q25 (ell_eq u)
                                     have q27 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q17 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q26)
                                     have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ordSw u))
                                     have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q28 q12
                                     have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast (ordSw u)) ((Nat.cast (Param.r u.base) ^ 100 : ℝ) :)
                                     have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q29 q30
                                     have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q18 q31
                                     have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q32 (ell_ordSw u)
                                     have q34 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q33
                                     have q35 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q27 q34
                                     have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                     have q41 := fun (q1 : @Not (@Ne ℝ (Nat.cast (ordSw u)) 0)) => have q37 := (OAI.NumberTheory.HeckeWeil.Money.Translate.nnpos _ q1 :); have q38 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q37 :);
                                       have q39 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q36 q38 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q35 q39 :)
                                     exact Classical.byContradiction q41)
  have hx := u.X_pos.ne'
  rw [u.P_eq, ell_ordSw, ← div_div, div_self ho,
    Nat.add_comm 1 u.dim, pow_mul, div_pow, one_pow]
  field_simp

lemma freq_identity :
    (u.X ^ 100 / u.P) * (ell u : ℝ) ^ u.dim = (ordSw u : ℝ) ^ u.dim := by
  have hx := u.X_pos.ne'
  rw [ell_ordSw, mul_pow, u.P_eq, pow_mul, pow_add, pow_one]
  field_simp

/-- Slack per ordinary packet (including the majority packet). -/
def loss : ℝ := (u.P ^ 210)⁻¹

lemma major_fraction {c : ℕ} (hc : c ≤ u.Y) :
    (1 - loss u) * (ell u : ℝ) ^ u.dim ≤ ((ell u - c : ℕ) : ℝ) ^ u.dim := by
  (suffices q0 : (@LT.lt ℝ _ 0 (Nat.cast (ell u))) → (1 - loss u) * Nat.cast (ell u) ^ u.dim ≤ Nat.cast (ell u - c) ^ u.dim from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
      have q3 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) q2
      have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
      have q5 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
      have q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
      have q7 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q4 q6
      have q8 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q7 (Param.r_eq u.base)
      have q9 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q3 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q8)
      have q10 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q9
      have q11 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
      have q12 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q11 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99))
      have q13 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
      have q14 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q12 q13
      have q15 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q14 (@And.left _ _ (@ParamV.P_bounds u))
      have q16 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q10 q15
      have q17 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q16
      have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
      have q19 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
      have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
      have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q13 q20
      have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
      have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22
      have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q19 q23
      have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q18 q24
      have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q25 (ell_eq u)
      have q27 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q17 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q26)
      have q29 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (ell u)))) => OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q27 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1)
      exact q0 (Classical.byContradiction q29)); intro hℓ)
  have h : c ≤ ell u := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := ParamV.P u ^ 300
                            let q3 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                              (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log q2))
                            let q4 := log (ParamV.P u)
                            have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 519900 q4
                            have q6 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q5
                            have q7 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                              (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1) _ q6
                            have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q3 _ q7
                            let q9 : ℝ := Nat.cast u.base.t
                            let q10 := q9 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
                            let q11 := log q10
                            let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597440000000000 q11
                            let q13 := log q9
                            let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 q13
                            let q15 := q14 + OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 (log (rexp
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                            let q16 : ℝ := Nat.cast (Param.r u.base)
                            let q17 := log q16
                            let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (log q17)
                            let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (log q4) + q18
                            let q20 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q9
                            let q21 := log q20
                            let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 q21
                            let q23 := q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                              (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q22)
                            let q24 := q12 + q15 + q23
                            have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q8
                            let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
                            let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1 + q26
                            let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 519900 q4)
                            let q29 := q28 + q3
                            have q30 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 300 (q27 + q3 + q24) (q29 + q24) q4 q25
                            have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 (log q2)
                            have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                              (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 (log 1)) _ q31
                            have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                              (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q32
                            have q34 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q33
                            have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q34
                            have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
                            have q37 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q30 q35 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q36)
                            let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log q2)
                            let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                              (log 1) + q38
                            let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q39
                            have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                            have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q41
                            have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ q42
                            have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q43
                            let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + q26
                            let q46 := q45 + q40
                            let q47 := q46 + q24
                            have q48 := OAI.NumberTheory.HeckeWeil.Money.payScale 17691280256219590715460845840377629313597439999998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q47
                              (q27 + q40 + q24) 1 q44
                            have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                            have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4) _ q49
                            have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1) _ q50
                            have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ q51
                            have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q52
                            have q54 := OAI.NumberTheory.HeckeWeil.Money.payScale 17691280256219590715460845840377629313597439999998267 1 q47
                              (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q4) + q40 + q24)
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q53
                            have q55 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q54 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                            have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 q15 _ q12 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 _ _ q14 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267 _)))
                            have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q56
                            have q58 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q57 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
                            have q59 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q55 q58
                            have q60 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q37 q59
                            have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 176912802562195907154608458403776293135974400
                              (log 1)
                            have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q61
                            have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                              (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q62
                            have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q63
                            let q65 := q14 + OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (log (rexp
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                            let q66 := q12 + q65 + q23
                            have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q64
                            have q68 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                            have q69 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 176912802562195907154608458403776293135974400 _) q67 q68
                            let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600
                              (log 1) + q38
                            let q71 := q45 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                              (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q70)
                            have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597440000000000 _ _ q23 q11
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597440000000000 _ q12 q65 q11
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597440000000000 q11)))
                            let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
                            let q74 := q73 + q65
                            let q75 := q71 + (q74 + q23)
                            have q76 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 100000000 q75 (q71 + q66) q11 q72
                            have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 176912802562195907154608458403776293135974400 q65 _ q73 q13
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 q14 _ _ q13
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 q13)))
                            have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q77
                            have q79 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 1 q75
                              (q71 + (q73 + (OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 q13 + OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (log (rexp
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + q23)) q13 q78
                            have q80 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9)
                            have q81 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q80
                            have q82 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q81
                            have q83 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q76 q79 q82
                            have q84 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q69 q83
                            have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800 176912802562195907154608458403776293135974400
                              (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                            have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q85
                            have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q86
                            have q88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q87
                            have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q88
                            have q90 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q89 q78
                            have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 q21
                            have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                              (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800 (log (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q91
                            have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q92
                            have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q93
                            have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q94
                            have q105 := fun (q96 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                              (q97 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                              have q99 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q96 :); have q100 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q97 :); have q103 := (fun (q98 : log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q101 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q100 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q98) :);
                              have q102 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q99 q101 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q102 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q103 :)
                            have q106 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q105 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                            have q107 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                            have q108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                            have q109 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                            have q110 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                            have q111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q110 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                              (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                            have q112 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q108 q111
                            have q113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q112 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                            have q114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q107 q113
                            have q115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q114
                            have q116 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q115 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9)
                            have q117 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q116 (Param.t_big u.base)
                            have q118 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q117
                            have q119 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q106 q118
                            have q120 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q119
                            have q121 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q90 q95 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q120)
                            let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 q21
                            let q123 := q74 + (q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                              (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q122))
                            have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1061476815373175442927650750422657758815846400 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000000255211775190703847597530955573826158592000000
                              (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                            have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q70 _ q124
                            have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q125
                            have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q126
                            let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q70
                            let q129 := q45 + q128 + q123
                            have q130 := OAI.NumberTheory.HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999997500000000000000000000000000000000000000000000000000000000025521177519070384759753095557382615859200 10000 q129
                              (q71 + q123) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q127
                            have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 q45 _ q128 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 _ _ q26 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 _)))
                            let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000353825605124391814309216916807552586271948800 1 + q26
                            let q133 := q132 + q128
                            have q134 := OAI.NumberTheory.HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999997500000000000000000000000000000000000000000000000000000000025521177519070384759753095557382615859200 6932 q129
                              (q133 + q123) 1 q131
                            have q135 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q130 q134 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                            have q136 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q121 q135
                            have q137 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q84 q136
                            have q138 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q60 q137
                            have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                              (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                            have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q139
                            have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q140
                            have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q141
                            have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q142
                            have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                              (log 1)
                            have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q144
                            have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q145
                            have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q146
                            have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q74 + (q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q122))) _ q147
                            have q149 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                            have q159 := fun (q150 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                              (q151 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                              have q153 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q150 :); have q154 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q151 :); have q157 := (fun (q152 : 1 ≤ log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q155 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q154 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q152) :); have q156 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q153 q155 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q156 :) :);
                              (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q157 :)
                            have q160 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q159 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                            have q161 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q149 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q106 q160
                            have q162 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q143 q148 q161
                            let q163 := OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006246400
                              (log 1) + q38
                            let q164 := q132 + (OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q163)
                            have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q91
                            have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q165
                            have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q166
                            have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q164 _ q167
                            let q169 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q22
                            have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 (log q17)
                            have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (log q4)) _ q170
                            have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q169 _ q171
                            have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q172
                            have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q164 _ q173
                            have q175 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q20
                            have q176 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
                            let q178 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
                            have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q178) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q20)
                            have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q17) _ q181
                            have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q178
                            have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20) _ q183
                            have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q17) _ q184
                            have q191 := fun (q177 : q178 = q20) (q179 : q178 ≤ q17) => have q186 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q182 q185 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q177) :); have q189 := (fun
                              (q180 : q17 < q20) => have q187 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q178 q17 q185 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q17
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17)) q179) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q17 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q17
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17)) q182 q180) :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q186 q187 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q188 :) :);
                              (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q189 :)
                            have q192 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q9 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                            have q193 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                            have q194 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q192 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q193)
                            have q195 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q9 q193
                            have q196 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16
                            have q197 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                            have q198 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q197 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                              (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q9 q9 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9)))
                            have q199 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q196 q198
                            have q200 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q199 (Param.r_eq u.base)
                            have q201 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q195 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q200)
                            have q202 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q191 q194 q201
                            have q203 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q175 _ _ _ q176 q119 q202
                            have q204 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q168 q174 q203
                            let q205 := q19 + q169
                            let q206 := q74 + q205
                            have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1061476815373175442927650750422657758815846400 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                            have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q207
                            have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q208
                            have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q206 _ q209
                            let q211 := q132 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q163)
                            have q212 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 6 (q211 + q206) (q164 + q206) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q210
                            have q213 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q212 q174
                            have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 q19 _ q169 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ _ q18 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
                            have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q214
                            let q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q17
                            have q219 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q17
                            have q224 := fun (q216 : 0 < q217) => have q222 := (fun (q218 : q17 ≤ 0) => have q220 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q219 q218 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q220 q216 :) :);
                              (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q222 :)
                            let q226 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q217
                            let q227 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q17
                            let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
                            let q233 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q20 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q178
                            let q234 := q232 + q226 + q233
                            have q235 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q234 (q227 + q226 + q233) q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q227 q226 q17
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17)))
                            have q236 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q234 (q232 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q217 + q233) q217 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q233 q217
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q226 _ q232 q217 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q217)))
                            have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q20
                            have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q178) _ q238
                            have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q232 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q217) _ q239
                            have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q178
                            have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20) _ q241
                            have q243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q232 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q217) _ q242
                            have q253 := fun (q225 : q226 = q227) (q228 : q178 = q20) (q229 : q178 ≤ q17) (q230 : 0 < q20) => have q237 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q235 q236
                              (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q225) :); have q244 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q240 q243 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q228) :);
                              have q245 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q237 q244 :); have q246 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q243 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q17
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q232 q227 _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17))) q229 :); have q251 := (fun (q231 : q217 ≤ 0) =>
                              have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q233 q217 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q226 _ q227 q217
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q217))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q231 :); have q248 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q233 _ q20 q239) q230) q247 :);
                              have q249 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q246 q248 :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q245 q249 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q250 :) :);
                              (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q251 :)
                            have q254 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q17
                            have q255 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q253 q254 q194 q201 q119
                            have q256 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q224 q255
                            let q258 := log (q16 ^ 100)
                            let q264 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q4
                            let q265 := q264 + q232
                            let q266 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q258
                            let q267 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q20 + (q266 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q178)
                            let q268 := q264 + q227
                            let q269 := q268 + q267
                            have q270 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q265 + q267) q269 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q232 q227 _ q17
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17)))
                            have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q258
                            have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q178) _ q271
                            have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q20) _ q272
                            have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q273
                            have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q178
                            have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q258) _ q276
                            have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20) _ q277
                            have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q278
                            let q284 := q264 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q17
                            have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20) _ q272
                            have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q284 _ q285
                            have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q17) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
                            have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20 + (q266 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q178)) _ q287
                            have q290 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
                              (OAI.NumberTheory.HeckeWeil.Money.scale 2 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q17 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20 + (q266 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q178)))
                            have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q20
                            have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q266 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q178) _ q291
                            have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q17) _ q292
                            have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q17
                            have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ q295
                            have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q267 _ q296
                            have q298 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q284 + q267) q269 q17 q297
                            have q305 := fun (q257 : q258 = q227) (q259 : q178 = q20) (q260 : q178 ≤ q17) (q261 : q258 ≤ q4) (q262 : 0 < q20) => have q275 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q270 q274
                              (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q257) :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q265 q20
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q20))) q279 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q259) :);
                              have q281 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q279 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q265 _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q232 _ q264 q17
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q17))) q260 :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q280 q281 :);
                              have q283 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q275 q282 :); have q289 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q286 q288 q261 :);
                              have q294 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q290 q293 q262 :); have q303 := (fun (q263 : q4 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q17) =>
                              have q299 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q284 _ q267 q4 q287) q298 q263 :);
                              have q300 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q294 q299 :); have q301 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q289 q300 :);
                              have q302 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q283 q301 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q302 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q303 :)
                            have q306 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q16 100
                            have q307 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q195 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q200)
                            have q308 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q307
                            have q309 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                            have q310 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q16 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q309 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q16 q16 _ _ q196 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q16 99))
                            have q311 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                            have q312 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q310 q311
                            have q313 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q312 (@And.left _ _ (@ParamV.P_bounds u))
                            have q314 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q308 q313
                            have q315 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q305 q306 q194 q201 q314 q119
                            have q316 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q17) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q17 _ q176 6) _ _ _
                              (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q256 q315
                            have q317 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q213 q215 q316
                            have q318 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q204 q317
                            have q319 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q162 q318
                            let q320 := OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 (log q4) + q18 + q169
                            have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q320 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 q15 q65 q73 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 _ _ q14 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267 _)))
                            have q322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q321
                            have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597439999998267 _ _ q320 q11
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597439999998267 q73 _ q15 q11
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597439999998267 q11)))
                            have q324 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q10
                            let q326 : ℝ := Nat.cast u.Y
                            have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q326
                            have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q329
                            have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)
                            have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q326) _ q331
                            have q340 := fun (q325 : q326 ≤ q10) (q327 : rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q326) =>
                              have q333 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q330 q332 q325 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q330 q327 :); have q338 := (fun (q328 : q10 < rexp
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
                              have q334 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q332 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q328 :); have q336 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q334 q335 :); have q337 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q333 q336 :);
                              (OAI.NumberTheory.HeckeWeil.Money.crash _ q337 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q338 :)
                            have q341 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q326
                            have q342 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
                            have q343 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                            have q344 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                            have q345 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                            have q346 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                            have q347 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q345 q346
                            have q348 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                            have q349 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                            have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q348 q349
                            have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q347 q350
                            have q352 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q344 q351
                            have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q352
                            have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
                            have q355 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q353 q354
                            have q356 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q108 q355
                            have q357 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                            have q358 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q356 q357
                            have q359 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q343 q358
                            have q360 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q342 q359
                            have q361 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) q360
                            have q362 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q341 q361
                            have q363 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q362 (ParamV.y_small u)
                            have q364 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q340 q363 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q326 _ q326 q115 q341)
                              (@ParamV.y_big u))
                            have q365 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ q324 (@exp_pos _) q364
                            have q366 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q322 q323 q365
                            let q367 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 q11 + q15
                            have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q367 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 q19 _ q169 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ _ q18 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
                            let q369 := OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q163
                            let q370 := q27 + q369
                            have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q370 _ q368
                            have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 1
                            have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q372
                            have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q369 _ q373
                            let q375 := q367 + q320
                            have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q374
                            have q377 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q371 q376
                            have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 22644838727961076115789882675683365521404723200 _ q369 q132 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 22644838727961076115789882675683365521404723200 _ _ q163 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 22644838727961076115789882675683365521404723200 _)))
                            let q379 := q211 + q375
                            have q380 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 128 q379 (q132 + q369 + q375) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q378
                            have q381 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q380
                            have q382 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q377 q381
                            let q383 := q367 + q205
                            have q384 := OAI.NumberTheory.HeckeWeil.Money.payScale 519900 340282366920938463463374607431768211456 (q370 + q383) q379 (log q4 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q382
                            let q391 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q20 + (q266 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q178)
                            let q392 := q268 + q391
                            have q393 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q265 + q391) q392 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q265 q268 _ q17
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q232 q227 q264 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17)))
                            have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q178
                            have q396 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q258) _ q395
                            have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20) _ q396
                            have q398 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q397
                            let q403 := q264 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q17
                            have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q178) _ q271
                            have q405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20) _ q404
                            have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q403 _ q405
                            have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q17) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
                            have q408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20 + (q266 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q178)) _ q407
                            have q410 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
                              (OAI.NumberTheory.HeckeWeil.Money.scale 2 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q17 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20 + (q266 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q178)))
                            have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q20
                            have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q266 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q178) _ q411
                            have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q17) _ q412
                            have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q17
                            have q416 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ q415
                            have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q391 _ q416
                            have q418 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q403 + q391) q392 q17 q417
                            have q425 := fun (q385 : q258 = q227) (q386 : q178 = q20) (q387 : q178 ≤ q17) (q388 : q258 ≤ q4) (q389 : 0 < q20) => have q394 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q393
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q391 _ q265 q258 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q258 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q266 _ _ q258 q271)))
                              (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q385) :); have q399 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q265 q20
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q20))) q398 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q386) :);
                              have q400 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q398 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q265 _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q232 _ q264 q17
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q17))) q387 :); have q401 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q399 q400 :);
                              have q402 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q394 q401 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q406 q408 q388 :);
                              have q414 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q410 q413 q389 :); have q423 := (fun (q390 : q4 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q17) =>
                              have q419 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q403 _ q391 q4 q407) q418 q390 :);
                              have q420 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q414 q419 :); have q421 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q409 q420 :);
                              have q422 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q402 q421 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q422 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q423 :)
                            have q426 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q425 q306 q194 q201 q314 q119
                            have q427 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q17) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q17 _ q176 5) _ _ _
                              (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q256 q426
                            have q428 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 128 q427
                            have q429 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q384 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 q370 _ q383 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 q27 q28 q369 q4 q7)) q428
                            have q430 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q366 q429
                            have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                              (log 1)
                            have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q431
                            have q433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q432
                            have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q433
                            have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q383 _ q434
                            have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q383 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _ q40 q28 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _ _ q39 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 22644838727961076115789882675683365521404723200 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _)))
                            let q437 := q28 + q40
                            have q438 := OAI.NumberTheory.HeckeWeil.Money.payScale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 1
                              (q28 + (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q39) + q383) (q437 + q383) (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q436
                            have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q367 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 q169 _ q19 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _ _ q22 _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _)))
                            have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q437 _ q439
                            have q441 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q438 q440
                            have q442 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q149 1
                            have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
                            have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q448
                            have q455 := fun (q443 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                              (q444 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                              have q446 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q443 :); have q447 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q444 :); have q453 := (fun (q445 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q450 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q449 q445 :); have q451 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q447 q450 :);
                              have q452 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q446 q451 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q452 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q453 :)
                            have q456 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q455 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                            have q457 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q442 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q456
                            have q458 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q435 q441 q457
                            have q459 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q367 _ q23 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q12 q15 q11
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 1733 q11)))
                            let q460 : ℝ := Nat.cast (ell u)
                            have q461 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q460
                            have q462 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                            have q463 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                            have q464 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q311 q463
                            have q465 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                            have q466 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q464 q465
                            have q467 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q462 q466
                            have q468 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q461 q467
                            have q469 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q468 (ell_eq u)
                            have q470 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q469
                            have q471 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ hℓ q470
                            have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
                            have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q326) _ q477
                            have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast c) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q460) _ q478
                            have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Nat.cast c)
                            have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q460) _ q481
                            have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q326 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q10)) _ q482
                            let q484 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Nat.cast c) + OAI.NumberTheory.HeckeWeil.Money.scale 2 q460
                            have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q326
                            have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q10) _ q485
                            have q487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q484 _ q486
                            have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q460
                            have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Nat.cast c)) _ q492
                            have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q326 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q10)) _ q493
                            have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q460) _ q481
                            have q496 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q326 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q10)) _ q495
                            have q503 := fun (q472 : q460 = q2) (q473 : Nat.cast c ≤ q326) (q474 : q326 ≤ q10) (q475 : q460 < Nat.cast c) => have q480 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q479
                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q460 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q460 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q460)))
                              (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q472) :); have q488 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q483 q487 q473 :);
                              have q489 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q480 q488 :); have q490 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q487 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q484 q10
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q10 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)))) q474 :);
                              have q497 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q494 q496 q475 :); have q501 := (fun (q476 : q10 < q2) => have q491 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q484 q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q10
                              (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q484 q2 q478) q476 :); have q498 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q491 q497 :);
                              have q499 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q490 q498 :); have q500 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q489 q499 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q500 :) :);
                              (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q501 :)
                            have q504 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast c)
                            have q505 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q504 q341
                            have q506 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q505 hc
                            have q507 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q504 q461
                            have q517 := fun (q1 : ¬c ≤ ell u) => have q508 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q507 q1 :); have q509 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q508 :);
                              have q510 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q503 q469 q506 q363 q509 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                              (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) _ _ _ q324 q471 q510 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q29 q437 _ _
                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q3 q40 q28 _ q33)) q459 q511 :); have q513 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q458 q512 :);
                              have q514 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q430 q513 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q319 q514 :);
                              have q516 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q138 q515 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q516 :)
                            exact Classical.byContradiction q517)
  rw [Nat.cast_sub h, ← le_div_iff₀ (pow_pos hℓ _), ← div_pow,
    sub_div, div_self hℓ.ne', sub_eq_add_neg (1 : ℝ) ((c:ℝ) / _)]
  refine le_trans ?_ (one_add_mul_le_pow (by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q3 : ℝ := Nat.cast (ell u)
                                              let q4 := log q3
                                              let q5 := q3⁻¹
                                              let q6 := q5 * Nat.cast c
                                              have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log q5)
                                              have q8 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q7
                                              have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ q8
                                              have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000
                                                (log q6) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast c)))) _ q9
                                              have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q4
                                              have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log q6) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast c))) _ q11
                                              have q13 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q5))) _ q12
                                              have q14 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q13
                                              have q15 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_inv q3)
                                              have q16 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q10 q14 q15
                                              have q17 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log q6)
                                              have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast c))) _ q17
                                              have q19 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4) _ q18
                                              have q20 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q5))) _ q19
                                              let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log q5)
                                              let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21
                                              let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + q22
                                              have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (Nat.cast c))
                                              let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q6)
                                              have q26 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ q24
                                              have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4) _ q26
                                              have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q27
                                              have q29 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ q9) q28
                                              let q31 := -q6
                                              let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q31
                                              have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q38 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
                                              have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q39
                                              have q41 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q40
                                              let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q6
                                              have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31)
                                              have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q43
                                              have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q44
                                              let q47 := q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q31 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                              let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 13862 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q47
                                              have q49 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q48 (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q47) 1
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 2 _)))
                                              have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                              have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q50
                                              have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1) _ q51
                                              have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q47 _ q52
                                              have q54 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q48 (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q47)
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) q53
                                              have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                              have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q56
                                              have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1) _ q57
                                              have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q47 _ q58
                                              have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q50
                                              have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1) _ q60
                                              have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q47 _ q61
                                              have q63 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q62
                                              have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q44
                                              let q69 := q42 + (q38 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                              have q70 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q56
                                              have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1) _ q70
                                              have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q71
                                              let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q69
                                              have q75 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 6931 q74 (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q69) 1
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ _ q69 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13862 _)))
                                              have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                              have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q76
                                              have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q77
                                              have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q78
                                              have q80 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 10000 q74 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q42 + (q38 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (log
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q79
                                              have q83 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 6932 q74 (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q69) 1
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13864 _ _ q69 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13864 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13864 _)))
                                              have q90 := fun (q30 : q31 = q31) (q32 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 1)
                                                (q33 : -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 = -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) (q34 : q31 < -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                                (q35 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                (q36 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                have q46 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q41 q45 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q30) :);
                                                have q55 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q49 q54 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q32) :); have q64 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q33 :);
                                                have q65 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q59 q63 q64 :); have q66 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q55 q65 :);
                                                have q67 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q46 q66 :); have q73 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q68 q72 q34 :);
                                                have q81 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q75 q80 q35 :); have q82 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q73 q81 :);
                                                have q84 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q80 q83 q36 :); have q88 := (fun (q37 : q6 ≤ 0) => have q85 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q84
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q6 _ q40 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q37) :); have q86 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q82 q85 :);
                                                have q87 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q67 q86 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q87 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q88 :)
                                              have q91 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q31
                                              have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                              have q93 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                              have q94 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q93
                                              have q95 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast c) q3
                                              have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast c) q5
                                              have q97 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q95 q96
                                              have q98 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q97
                                              have q99 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q94 q98
                                              let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4 + (q25 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (Nat.cast c)))
                                              let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q22 + q106
                                              have q108 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 q107 (q23 + q106) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ q23 _ _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
                                              have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                              have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q109
                                              have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q110
                                              have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q106 _ q111
                                              let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21) + q106
                                              have q114 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 q107 q113 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q112
                                              have q115 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q108 q114 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                                              have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                              have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q118
                                              have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q119
                                              have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q106 _ q120
                                              let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21
                                              let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q122 + q106
                                              have q124 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 q123 q113 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q121
                                              let q125 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + q122
                                              have q126 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 q123 (q125 + q106) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ q106 _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ q122 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
                                              have q127 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q124 q126 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                              have q135 := fun (q128 : 0 < q6) (q129 : 0 ≤ q5) => have q133 := (fun (q130 : @LE.le ℝ _ (Nat.cast c) 0) => have q131 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q129 q130 :);
                                                (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q131 q128 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q133 :)
                                              have q136 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                                              have q137 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q3) q136
                                              have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast c)
                                              have q140 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q139 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                                              have q141 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q140 h
                                              have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                              have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q144
                                              have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ q145
                                              let q147 := q25 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast c))
                                              have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + q147) _ q146
                                              have q149 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                              have q150 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                              have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q42 q38 q6 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6))
                                              have q156 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q155
                                              have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q38 _ q42 q31 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31))
                                              have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                              have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q159
                                              have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q42 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q31) _ q160
                                              have q162 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q161
                                              have q170 := fun (q151 : q31 = q31) (q152 : -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 = -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                                (q153 : q31 < -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) => have q158 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q156 q157
                                                (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q151) :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q152 :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q70) q162 q163 :); have q165 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q164 :); have q168 := (fun
                                                (q154 : q6 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) => have q166 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q31 _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q31 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q38 _ q42 q31 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31)))
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q56)) q153) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q6 _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q42 q38 q6 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)))
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q159)) q154) :);
                                                have q167 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q165 q166 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q167 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q168 :)
                                              have q177 := fun (q1 : ¬-2 ≤ -(Nat.cast c / q3)) => have q100 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q99 q1 :);
                                                have q101 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q100 :); have q102 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q90 q91
                                                (OAI.NumberTheory.HeckeWeil.Money.DB.qVal 1 0) q92 q101 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper :);
                                                have q103 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q102 :); have q104 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q103 :);
                                                have q105 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q20 q29 q104 :); have q116 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q105 q115 :);
                                                have q117 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q16 q116 :); have q138 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q135 q102 q137 :);
                                                have q142 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q138 q141 :); have q143 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q106 q125 _ q27) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q125 q4
                                                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q4 q11)) q142 :); have q171 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q170 q91 q92 q101 :);
                                                have q172 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q149 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) q150 q171 :);
                                                have q173 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q148 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q23 _
                                                (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q147 _ _ _ q18)) q172 :); have q174 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q143 q173 :);
                                                have q175 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q127 q174 :); have q176 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q117 q175 :);
                                                (OAI.NumberTheory.HeckeWeil.Money.crash _ q176 :)
                                              exact Classical.byContradiction q177)) _)
  rw [mul_neg, ← sub_eq_add_neg, sub_le_sub_iff_left]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (ell u)
   let q3 : ℝ := Nat.cast (Param.r u.base)
   let q4 := log q3
   have q5 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q6 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q5 2
   have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
   have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q12
   have q19 := fun (q7 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q8 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q10 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q7 :); have q11 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q8 :); have q17 := (fun
     (q9 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q14 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q13 q9 :); have q15 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q11 q14 :);
     have q16 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q10 q15 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q16 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q17 :)
   have q20 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q19 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q21 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q6 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q20
   have q22 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q23 q26
   have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q22 q28
   have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q29
   let q31 : ℝ := Nat.cast u.base.t
   have q32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q31
   have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q30 q32
   have q34 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q33 (Param.t_big u.base)
   have q35 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q34
   have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q21 q35
   let q38 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q31)
   let q39 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q31
   have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q38) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q39)
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q42
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q39) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q38)
   have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q44
   have q51 := fun (q37 : q38 = q39) (q40 : q38 ≤ q4) => have q46 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q45 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q37) :); have q49 := (fun (q41 : q4 < q39) =>
     have q47 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q38 q4 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q40)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q43 q41) :);
     have q48 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q46 q47 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q48 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q49 :)
   have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q31 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q53 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q54 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q52 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q53)
   have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q31 q53
   have q56 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q57 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q56 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q31 q31 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q32))
   have q58 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q57
   have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q58 (Param.r_eq u.base)
   have q60 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q55 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q59)
   have q61 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q51 q54 q60
   have q62 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q36 q61
   let q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q4
   have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q4
   have q71 := fun (q63 : q64 ≤ 0) => have q69 := (fun (q65 : 0 < q4) => have q67 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q66 q65 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q67 q63 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q69 :)
   let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q64
   let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4
   let q76 := log (q3 ^ 100)
   let q77 := log (ParamV.P u)
   let q82 := log (ParamV.P u ^ 210)⁻¹
   let q83 := q2⁻¹
   let q84 : ℝ := Nat.cast c * Nat.cast u.dim
   let q85 := q83 * q84
   let q86 := log q85
   let q88 := log (Nat.cast u.Y)
   let q91 := log q84
   let q92 := log (Nat.cast u.dim)
   let q95 := log (ParamV.P u ^ 300)
   let q96 := log q2
   let q98 := log q83
   let q101 := log (q31 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
   let q103 := log q31
   let q116 := log (ParamV.P u ^ 210)
   let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 1 + OAI.NumberTheory.HeckeWeil.Money.scale 37500 q77
   let q120 := q119 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1)))
   let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q91
   let q122 := q121 + OAI.NumberTheory.HeckeWeil.Money.scale 125 (log (Nat.cast c))
   let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q96 + q122
   have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 125 q116
   let q125 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 125 q98
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q124
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q126
   have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q127
   let q129 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q86
   let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q92 + q129
   let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log q4)
   let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log q77) + q131
   let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q95 + q132
   let q134 := q130 + q133
   let q135 := OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237888000000000000 q101
   let q136 := OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 q103
   let q137 := q136 + OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q138 := q135 + q137
   let q139 := log q39
   let q140 := OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 q139
   let q141 := OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237888000000000000 q88
   let q142 := OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q140 + q141)
   let q143 := q138 + q142
   let q144 := q134 + q143
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ q128
   let q146 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q116 + q125 + q123
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37500 26250 q77
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 1) _ q147
   have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1))) _ q148
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q149
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ q150
   let q152 := OAI.NumberTheory.HeckeWeil.Money.scale 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 1 + OAI.NumberTheory.HeckeWeil.Money.scale 63750 q77 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1)))
   have q153 := OAI.NumberTheory.HeckeWeil.Money.payScale 125 210 (q120 + q146 + q144) (q152 + q146 + q144) q77 q151
   have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q82
   have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 125 q98) _ q156
   let q158 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q116
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q157
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q159
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ q161
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 125 q98
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 250 q82) _ q165
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q166
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q167
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q168
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ q169
   have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 125 q96
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q171
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q158 + (OAI.NumberTheory.HeckeWeil.Money.scale 250 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q98)) _ q172
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q173
   have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ q174
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q175
   let q179 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q96 + q122
   let q180 := q158 + (OAI.NumberTheory.HeckeWeil.Money.scale 250 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q98) + q179
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 26250 37500 q77
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 1) _ q181
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1))) _ q182
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q183
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ q184
   let q186 := OAI.NumberTheory.HeckeWeil.Money.scale 26250 q77
   let q187 := OAI.NumberTheory.HeckeWeil.Money.scale 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 1 + q186
   let q188 := q187 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1))) + q180
   have q189 := OAI.NumberTheory.HeckeWeil.Money.payScale 125 300 (q188 + q144) (q152 + q180 + q144) q77 q185
   have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q143 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q133 _ q130 q95 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 _ _ q132 q95
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q95)))
   have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q188 _ q190
   have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 26533092207701525515477305796232836578017279999982672499999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 3828176627860557713962964333607392378879999999997500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q193
   have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1))) _ q194
   have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q195
   let q197 := OAI.NumberTheory.HeckeWeil.Money.scale 250 q95 + q132
   let q198 := q130 + q197
   let q199 := q198 + q143
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q199 _ q196
   let q201 := OAI.NumberTheory.HeckeWeil.Money.scale 26533092207701525515477305796232836578017279999982672499999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 1 + q186
   let q202 := q201 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1))) + q180
   let q203 := q202 + q199
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payScale 382817662786055771396296433360739237887999999999750 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q203 (q188 + q199) 1 q200
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 382817662786055771396296433360739237887999999999750 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1)) _ q205
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q206
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q207
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q199 _ q208
   have q210 := OAI.NumberTheory.HeckeWeil.Money.payScale 382817662786055771396296433360739237887999999999750 1 q203 (q201 + (OAI.NumberTheory.HeckeWeil.Money.scale 765635325572111542792592866721478475775999999999500
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1))) + q180 + q199)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q209
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 382817662786055771396296433360739237887999999999750 q137 _ q135 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 382817662786055771396296433360739237887999999999750 _ _ q136 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 382817662786055771396296433360739237887999999999750 382817662786055771396296433360739237887999999999750 _)))
   have q216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q198 _ q215
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q202 _ q216
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3828176627860557713962964333607392378880000 3828176627860557713962964333607392378880000 (log 1)
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q219
   have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q220
   have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q221
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q222
   let q224 := q136 + OAI.NumberTheory.HeckeWeil.Money.scale 765635325572111542792592866721478475775999999999500 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q225 := q198 + (q135 + q224 + q142)
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q225 _ q223
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q198 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 382817662786055771396296433360739237888000000000000 _ _ q142 q101
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 382817662786055771396296433360739237888000000000000 _ q135 q224 q101 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 382817662786055771396296433360739237888000000000000 q101)))
   let q229 := q201 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1)))
   let q230 := q229 + q180
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q228
   let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q101
   let q233 := q232 + q224
   let q234 := q230 + (q198 + (q233 + q142))
   have q235 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378880000 100000000 q234 (q230 + q225) q101 q231
   have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3828176627860557713962964333607392378880000 q224 _ q232 q103
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3828176627860557713962964333607392378880000 q136 _ _ q103
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3828176627860557713962964333607392378880000 3828176627860557713962964333607392378880000 q103)))
   have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q198 _ q236
   have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q237
   let q239 := q232 + (OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 q103 + OAI.NumberTheory.HeckeWeil.Money.scale 765635325572111542792592866721478475775999999999500 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + q142
   have q240 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378880000 1 q234 (q230 + (q198 + q239)) q103 q238
   have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 _ q130 q197 q86 (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 _ q129 _ q86
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 125 q86)))
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q244
   let q246 := q158 + (OAI.NumberTheory.HeckeWeil.Money.scale 250 q82 + OAI.NumberTheory.HeckeWeil.Money.scale 125 q98)
   have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q91
   have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 125 (log (Nat.cast c))) _ q247
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q96) _ q248
   have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ q249
   have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q229 _ q250
   let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q86
   let q253 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q92 + q252 + q197 + q239
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q253 _ q251
   have q255 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q230 _ _ q98 (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q180 _ q229 q98
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 _ _ q179 q98 q167))) q254
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 (log (Nat.cast c))
   have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q257
   have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q96) _ q258
   have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ q259
   have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q229 _ q260
   have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q253 _ q261
   have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 _ _ q197 q92 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 _ _ q252 q92
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q92)))
   let q264 := q246 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q96 + (q121 + OAI.NumberTheory.HeckeWeil.Money.scale 250 (log (Nat.cast c))))
   let q265 := q229 + q264
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q263
   have q267 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q262 q266
   let q269 := OAI.NumberTheory.HeckeWeil.Money.scale 250 q92 + q252
   let q270 := q269 + q197
   have q271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3828176627860557713962964333607392378880000 _ q142 q233 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3828176627860557713962964333607392378880000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3828176627860557713962964333607392378880000 _)))
   have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q271
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q272 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3828176627860557713962964333607392378880000 _ _ q265 q103
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3828176627860557713962964333607392378880000 _ q239 q270 q103 q236))
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3828176627860557713962964333607392378880000 q140 _ q141 q139
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3828176627860557713962964333607392378880000 3828176627860557713962964333607392378880000 q139))
   have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q274
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ q275
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q276
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3828176627860557713962964333607392378880000 26533092207701525515477305796232836578017279999982672499999999999999999999999999999999999999999999999999997745833391928743037086697626930606149408701546496 1
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q284
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) _ q285
   have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q286
   let q288 := OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 q139
   let q289 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q288 + q141)
   let q290 := q270 + (q233 + q289)
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q287
   let q292 := OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 1 + q186
   let q293 := q292 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) + q264 + q290
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378879999999997499999999999999999999999999999999999999999999999999999999674770363862176170406391231702583487145967616 6931 q293 (q265 + q290) 1 q291
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748201301583383576566727502389203832468930560000 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996747703638621761704063912317025834871459676160000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1)) _ q295
   have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q296
   have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q297
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q298
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q299
   let q301 := q292 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 76563532557211154279259286672147847577599999999949999999999999999999999999999999999999999999999999999999993495904940205145280630639819415038703928606720000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) + q264 + q290
   have q302 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378879999999997499999999999999999999999999999999999999999999999999999999674770363862176170406391231702583487145967616 10000 q293 q301 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q300
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996747726607681528867410196094811836515813949440000 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748178332523616413220443724603202188114657280000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1)) _ q304
   have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q305
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q306
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q307
   have q309 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q308
   let q310 := q292 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996747726607681528867410196094811836515813949440000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) + q264 + q290
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378879999999997499999999999999999999999999999999999999999999999999999999674817833252361641322044372460320218811465728 10000 q310 q301 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q309
   have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3828176627860557713962964333607392378880000 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 1
   have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q312
   have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996747726607681528867410196094811836515813949440000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) _ q313
   have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q314
   have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q315
   let q317 := OAI.NumberTheory.HeckeWeil.Money.scale 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745841048281998758202125552859273364193459306496 1 + q186
   let q318 := q317 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996747726607681528867410196094811836515813949440000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1)))
   let q319 := q318 + q264
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378879999999997499999999999999999999999999999999999999999999999999999999674817833252361641322044372460320218811465728 6932 q310 (q319 + q290) 1 q316
   have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q289 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 382817662786055771396296433360739237887999999999750 q137 q224 q232 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 382817662786055771396296433360739237887999999999750 _ _ q136 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 382817662786055771396296433360739237887999999999750 382817662786055771396296433360739237887999999999750 _)))
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ q322
   have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q319 _ q323
   let q325 := q232 + q137
   have q326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 382817662786055771396296433360739237887999999999750 q141 _ q288 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 382817662786055771396296433360739237888000000000000 382817662786055771396296433360739237887999999999750 q88))
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q325 _ q326
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ q327
   have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q319 _ q328
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 382817662786055771396296433360739237888000000000000 _ _ q288 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 382817662786055771396296433360739237887999999999750 382817662786055771396296433360739237888000000000000 q88))
   have q334 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q325 _ q333
   have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ q334
   have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q319 _ q335
   have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 382817662786055771396296433360739237888000000000000 q101
   have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q337
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q288 + OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750 q88)) _ q338
   have q340 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ q339
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q319 _ q340
   have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q95
   have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q343
   have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q344
   let q346 := q138 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q288 + OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750 q88))
   have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q346 _ q345
   have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q319 _ q347
   let q349 := q269 + q133
   let q350 := q349 + q346
   have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q350 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q264 _ q318 q96 (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 _ _ q246 q96
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 _ _ _ q96 q171)))
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q350 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 _ _ q318 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q123 _ q246 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q122 _ _ _ q258)))
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 _ _ q288 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 382817662786055771396296433360739237887999999999750 125 q88))
   have q355 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q354
   have q356 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q349 _ q355
   have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q318 + (q246 + q123)) _ q356
   let q362 := OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999875 q88
   have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q138 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q288 + q362))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q269 _ q133 q86 (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q252 q129 _ q86 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 125 q86)))
   let q364 := q158 + q125 + q123
   let q365 := q318 + q364
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q363
   have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3828176627860557713962964333607392378880000 3828176627860557713962964333607392378880000 q139
   have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q362 _ q368
   have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q369
   have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q370
   let q372 := OAI.NumberTheory.HeckeWeil.Money.scale 250 q92 + q129
   let q373 := q372 + q133
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q373 _ q371
   have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q374
   have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3828176627860557713962964333607392378880000 3828176627860557713962964333607392378880000 (log q4)
   have q377 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log q77)) _ q376
   have q378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 125 q95) _ q377
   have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q378
   let q380 := q140 + q362
   let q381 := q138 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q380)
   have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q379
   have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q382
   have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996747703638621761704063912317025834871459676160000 22969059767163346283777786001644354273280000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1)) _ q385
   have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q386
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q317 _ q387
   have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q388
   let q390 := q373 + q381
   have q391 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ q389
   let q392 := q317 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996747703638621761704063912317025834871459676160000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) + q364
   have q393 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378880000 6 (q392 + q390) (q365 + q390) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q391
   have q394 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q393 q383
   have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3828176627860557713962964333607392378880000 3828176627860557713962964333607392378880000 (log q77)
   have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q131 _ q395
   have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 125 q95) _ q396
   have q398 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q397
   have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q398
   have q400 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q392 _ q399
   have q401 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q77
   have q408 := fun (q402 : 0 < q64) => have q406 := (fun (q403 : q4 ≤ 0) => have q404 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q66 q403 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q404 q402 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q406 :)
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 3828176627860557713962964333607392378880000 1
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q414
   have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748193645230127855451299576460536617684172800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) _ q415
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q416
   let q418 := q372 + (OAI.NumberTheory.HeckeWeil.Money.scale 125 q95 + (OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log q77) + q131)) + q381
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q418 _ q417
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3828176627860557713962964333607392378880000 q390 _ _ _ q399) q419
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996747703638621761704063912317025834871459676160000 490006608366151387387259434701746224496640000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1)) _ q421
   have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q422
   have q424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q317 _ q423
   have q425 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q424
   have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q418 _ q425
   let q427 := q392 + q418
   have q428 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378880000 128 q427 (q317 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748193645230127855451299576460536617684172800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) + q364 + q418) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q426
   have q429 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q428
   have q430 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q420 q429
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payScale 11250 340282366920938463463374607431768211456 (q187 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748193645230127855451299576460536617684172800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) + q364 + q390) q427 (log q77 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q430
   have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 26250 11250 q77
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 26536920384329386073191268760566443970396159999982669999999999999999999999999999999999999999999999999999997745837220105370897644411589894939756801080426496 1) _ q432
   have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748193645230127855451299576460536617684172800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757760000 (log 1))) _ q433
   have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q434
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ q435
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748193645230127855451299576460536617684172800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q219
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q440
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q441
   have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q442
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ q443
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748193645230127855451299576460536617684172800000 7656353255721115427925928667214784757760000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1)) _ q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q447
   have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q448
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _ q449
   let q451 := q120 + q364
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payScale 3828176627860557713962964333607392378880000 2 (q119 + (OAI.NumberTheory.HeckeWeil.Money.scale 382817662786055771396296433360739237887999999999750
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 38281766278605577139629643336073923788799999999974999999999999999999999999999999999999999999999999999999996748193645230127855451299576460536617684172800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log 1))) + q364 + q390) (q451 + q390) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q450
   have q453 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3828176627860557713962964333607392378880000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q454 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q380 _ q453
   have q455 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q454
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q373 _ q455
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q451 _ q456
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q452 q457
   have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q92
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q129 _ q460
   have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q461
   have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q138 + (OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q380)) _ q462
   have q464 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q451 _ q463
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 382817662786055771396296433360739237887999999999875 125 q88
   have q466 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q140 _ q465
   have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3828176627860557713962964333607392378880000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q466
   have q468 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q467
   have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q468
   have q470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q451 _ q469
   have q479 := fun (q72 : q73 = q74 → q38 = q39 → 0 < q64 → q4 ≤ q38 → 0 < q39) (q75 : q76 = q74 → q73 = q74 → q76 ≤ q77 → 0 < q64 → OAI.NumberTheory.HeckeWeil.Money.scale 32 q4 ≤ q77)
     (q78 : q76 = q74 → q73 = q74 → q76 ≤ q77 → 0 < q64 → OAI.NumberTheory.HeckeWeil.Money.scale 64 q4 < q77) (q79 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q80 : q39 ≤ q4) (q81 : q82 < q86) (q87 : log (Nat.cast c) ≤ q88) (q89 : q76 ≤ q77) (q90 : q91 = log (Nat.cast c) + q92) (q93 : q4 ≤ q38) (q94 : q95 ≤ q96) (q97 : q86 = q98 + q91)
     (q99 : q38 = q39) (q100 : q88 ≤ q101) (q102 : OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q101 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q103) (q104 : q92 ≤ q88) (q105 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q88) (q106 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q107 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q108 : log 1 = 0) (q109 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q110 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q111 : q73 = q74) (q112 : q76 = q74) (q113 : q95 = OAI.NumberTheory.HeckeWeil.Money.scale 300 q77) (q114 : q98 = -q96) (q115 : q82 = -q116) (q117 : q116 = OAI.NumberTheory.HeckeWeil.Money.scale 210 q77) =>
     have q154 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q117 :); have q155 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q145 q153 q154 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payNeg 125 _ _ q116 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 _ _ q144 q116 (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q146 _ q152 q116 q127))) q162
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q115) :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q155 q163 :); have q177 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q114 :);
     have q178 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q170 q176 q177 :); have q192 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q189 q191 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q113) :);
     have q211 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q204 q210 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q110) :); have q212 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q192 q211 :);
     have q213 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q178 q212 :); have q214 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q164 q213 :); have q218 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q209 q217
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q109) :); have q227 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 3828176627860557713962964333607392378880000 _) q226
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q108) :); have q241 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q235 q240 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q102) :);
     have q242 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q227 q241 :); have q243 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q218 q242 :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q245 q255
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q86 _ q97) :); have q268 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q254 q267 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q91 _ q90) :);
     have q303 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q294 q302 q107 :); have q321 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q311 q320 q106 :);
     have q330 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q329 q105 :); have q331 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q321 q330 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q303 q331 :);
     have q342 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q336 q341 q100 :); have q352 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q348 q351 q94 :);
     have q358 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q353 q357 q87 :); have q359 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q352 q358 :); have q360 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q342 q359 :);
     have q361 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q332 q360 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 _ _ _ q82
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 _ _ q318 q82 q160)) q366 q81 :); have q459 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q444 q458 q79 :);
     have q471 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q464 q470 q104 :); have q472 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q459 q471 :); have q477 := (fun (q118 : 0 < q64) =>
     have q278 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q72 q111 q99 q118 q93) :); have q279 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q273 q277 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q278) :);
     have q280 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q268 q279 :); have q281 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q256 q280 :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q243 q281 :);
     have q283 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q214 q282 :); have q384 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q375 q383 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q39 q139
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q39) _ q4 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) (q72 q111 q99 q118 q93) q80) :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q408 q118 :);
     have q410 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q4) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 6) _ _ _ q401 q409 (q78 q112 q111 q89 q118) :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q394 q400 q410 :);
     have q412 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q384 q411 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q367 q412 :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _
     (OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 5) _ _ _ q401 q409 (q75 q112 q111 q89 q118) :);
     have q438 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q401 128 q437 :); have q439 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q431 q436 q438 :);
     have q473 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q439 q472 :); have q474 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q413 q473 :); have q475 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q361 q474 :);
     have q476 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q283 q475 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q476 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q477 :)
   let q485 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q64
   let q486 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q38
   let q487 := q74 + q485 + q486
   have q488 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q487 (q74 + q73 + q486) q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q73 q74 q64
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q64)))
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q487 (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q485 + q486) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q486 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q74 _ q485 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4)))
   have q493 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q38
   have q494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q39) _ q493
   have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q485) _ q494
   have q496 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q39
   have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q38) _ q496
   have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q485) _ q497
   have q501 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q485 + (OAI.NumberTheory.HeckeWeil.Money.scale 200 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q38))
   have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q64)
   have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q38) _ q502
   have q511 := fun (q480 : q73 = q74) (q481 : q38 = q39) (q482 : 0 < q64) (q483 : q4 ≤ q38) => have q490 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q480 :);
     have q491 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q488 q489 q490 :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q481 :);
     have q499 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q495 q498 q492 :); have q500 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q491 q499 :);
     have q504 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q501 q503 q482 :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q74 _ q73 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q486 _ q38 q494) q483 :); have q509 := (fun (q484 : q39 ≤ 0) =>
     have q506 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q39 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ _ q39 q497)
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q484) q505 :); have q507 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q504 q506 :); have q508 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q500 q507 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q508 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q509 :)
   have q512 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q511
   let q518 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q77
   let q519 := q518 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
   let q520 := OAI.NumberTheory.HeckeWeil.Money.scale 17 q64
   let q521 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q76
   let q522 := q520 + q521
   let q523 := q518 + OAI.NumberTheory.HeckeWeil.Money.scale 2500 q4
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 (q519 + q522) (q523 + q522) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2500 _ _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2500 q4)))
   let q526 := OAI.NumberTheory.HeckeWeil.Money.scale 50 q76
   let q527 := q485 + q526
   let q528 := q519 + q527
   have q529 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 1 q528 (q519 + (q520 + q526)) q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 _ _ q519 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 q485 q520 _ q64
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q64)))
   let q530 := q518 + OAI.NumberTheory.HeckeWeil.Money.scale 1700 q4
   have q531 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 100 q528 (q530 + q527) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 q519 _ q527 q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1700 _ _ q518 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1700 q4)))
   let q536 := q485 + q521
   let q537 := q523 + q536
   have q538 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 32 (q530 + q536) q537 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 q530 q523 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 800 _ _ q518 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 800 q4)))
   have q540 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q64
   have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q521 _ q540
   have q542 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q523 _ q541
   have q549 := fun (q513 : q76 = q74) (q514 : q73 = q74) (q515 : q76 ≤ q77) (q516 : 0 < q64) => have q525 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q524 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q522 _ q519 q76
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q521 _ q520 q76 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q76))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q513) :);
     have q532 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q514 :); have q533 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q529 q531 q532 :); have q534 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q525 q533 :);
     have q535 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 _ q527 q530 q76 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q521 q526 q485 q76
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q76))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q530 _ _ q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q518 _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q77))) q515 :); have q543 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payZero 17 q537) q542 q516 :); have q547 := (fun
     (q517 : q77 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q4) => have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q530 _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q518 _ _ q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q77))) q538 q517 :); have q544 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q539 q543 :);
     have q545 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q535 q544 :); have q546 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q534 q545 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q546 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q547 :)
   have q550 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q549
   let q556 := OAI.NumberTheory.HeckeWeil.Money.scale 9 q64
   let q557 := q556 + q521
   have q558 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 (q519 + q557) (q523 + q557) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 q519 q523 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2500 _ _ q518 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2500 q4)))
   have q560 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 1 q528 (q519 + (q556 + q526)) q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 9 q527 _ q519 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9 q485 q556 q526 q64
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9 q64)))
   let q561 := q518 + OAI.NumberTheory.HeckeWeil.Money.scale 900 q4
   have q562 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 100 q528 (q561 + q527) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 900 q519 _ q527 q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 900 _ _ q518 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 900 q4)))
   have q566 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q76
   have q567 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q485 _ q566
   have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ q567
   have q570 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 900 1600 q4
   have q571 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q518 _ q570
   have q572 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q536 _ q571
   have q573 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 64 (q561 + q536) q537 q4 q572
   have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q521 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9 q64)
   have q576 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q523 _ q575
   have q583 := fun (q551 : q76 = q74) (q552 : q73 = q74) (q553 : q76 ≤ q77) (q554 : 0 < q64) => have q559 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q558 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q557 _ q519 q76
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q521 q526 q556 q76 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q76))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q551) :);
     have q563 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q552 :); have q564 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q560 q562 q563 :); have q565 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q559 q564 :);
     have q569 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q568 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q561 _ q536 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q518 _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q77))) q553 :); have q577 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payZero 9 q537) q576 q554 :); have q581 := (fun
     (q555 : q77 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q4) => have q574 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q561 _ q536 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q518 _ _ q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q77))) q573 q555 :); have q578 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q574 q577 :);
     have q579 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q569 q578 :); have q580 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q565 q579 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q580 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q581 :)
   have q584 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q583
   have q585 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (ParamV.P u ^ 210 :)
   have q593 := fun (q586 : (0 < ParamV.P u ^ 300 :)) (q587 : 0 ≤ ParamV.P u) => have q591 := (fun (q588 : ParamV.P u ≤ 0) => have q589 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 299 q587 q588 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q589 q586 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q591 :)
   have q594 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
   have q595 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q596 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
   have q597 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q595 q596
   have q598 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
   have q599 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q597 q598
   have q600 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q594 q599
   have q601 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q600
   have q602 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q601 (ell_eq u)
   have q603 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q602
   have q604 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ hℓ q603
   have q605 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q606 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q605 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 99))
   have q607 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q606 q595
   have q608 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q607 (@And.left _ _ (@ParamV.P_bounds u))
   have q609 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q3 50) q608
   have q610 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q593 q604 q609
   have q611 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 210 q610
   have q612 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q585 q611
   have q613 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast u.dim)
   have q614 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast c) q2
   have q615 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast c) q83
   have q616 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q614 q615
   have q617 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q613 q616
   have q618 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q617 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q85 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q83 _ _))
   have q619 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 210
   have q620 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 209
   have q621 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q595 q620
   have q622 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 209
   have q623 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q621 q622
   have q624 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q619 q623
   have q625 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q624
   have q626 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (loss u) _ _ q618 q625
   have q637 := fun (q630 : 0 < q84) (q631 : @LE.le ℝ _ 0 (Nat.cast u.dim)) => have q635 := (fun (q632 : @LE.le ℝ _ (Nat.cast c) 0) => have q633 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q632 q631 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q633 q630 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q635 :)
   have q645 := fun (q638 : 0 < q85) (q639 : 0 ≤ q83) => have q643 := (fun (q640 : q84 ≤ 0) => have q641 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q639 q640 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q641 q638 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q643 :)
   have q646 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 105
   have q647 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q585 q646
   have q649 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q650 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q2) q649
   have q652 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q613
   have q654 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast c)
   have q655 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)
   have q656 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q654 q655
   have q657 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q656 hc
   have q659 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q55 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q59)
   have q660 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q659
   have q661 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q660 q608
   have q663 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q59
   have q664 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q659 q663
   have q665 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q604 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q602)
   have q667 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
   have q668 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
   have q669 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
   have q670 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q671 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
   have q672 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q670 q671
   have q673 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q674 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q675 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q673 q674
   have q676 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q672 q675
   have q677 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q669 q676
   have q678 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q677
   have q679 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
   have q680 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q678 q679
   have q681 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q23 q680
   have q682 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q683 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q681 q682
   have q684 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q668 q683
   have q685 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q667 q684
   have q686 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q32 q685
   have q687 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q655 q686
   have q688 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q687 (ParamV.y_small u)
   have q689 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q30 q655) (@ParamV.y_big u))) q688
   have q690 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q32
   have q691 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q690
   have q692 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q23 q613
   have q693 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q692 (And.left (ParamV.dim_bounds u))
   have q694 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q693
   have q695 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q613 q655
   have q696 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q695 (And.right (ParamV.dim_bounds u))
   have q697 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q694 q696
   have q698 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q699 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q4
   have q700 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 100
   have q701 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
   have q702 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 210
   have q706 := fun (q1 : ¬Nat.cast u.dim * (Nat.cast c / q2) ≤ loss u) => have q627 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q626 q1 :); have q628 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q627 :);
     have q629 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q612 q628 :); have q648 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q647 q628 :); have q651 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q645 q648 q650 :);
     have q653 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q637 q651 q652 :); have q658 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q653 q657 :); have q662 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q651 :);
     have q666 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q648 :); have q703 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q479 q512 q550 q584 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q6 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q20) q61 q629 q658 q661 q662 q664 q665 q666 q54 q689 q691 q697 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _)
     (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q30 q655)
     (@ParamV.y_big u))) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q698 q699 q700 q701 (log_inv q2) (log_inv (ParamV.P u ^ 210 :)) q702 :);
     have q704 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q71 q703 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q62 q704 :)
   exact Classical.byContradiction q706)

lemma ordinary_fraction {c : ℕ} (hc : c ≤ u.Y) :
    (1 - (u.P ^ 200)⁻¹ + loss u) * (ell u : ℝ) ^ u.dim ≤
      ((ell u - c : ℕ) : ℝ) ^ u.dim := by
  refine le_trans ?_ (major_fraction u hc)
  exact mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := 1 - (ParamV.P u ^ 200)⁻¹ + loss u
                                        let q3 : ℝ := Nat.cast u.base.t
                                        let q4 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q3
                                        let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 q4
                                        let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5
                                        let q7 := log (ParamV.P u ^ 210)
                                        let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q7
                                        let q9 := (ParamV.P u ^ 210)⁻¹
                                        let q10 := log q9
                                        let q11 := q8 + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q10
                                        let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q11
                                        let q13 := q6 + q12
                                        let q14 : ℝ := Nat.cast (Param.r u.base)
                                        let q15 := log q14
                                        let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 q15 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                        let q17 := log (ParamV.P u)
                                        have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811822080 q17
                                        have q19 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q18
                                        have q20 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q19
                                        have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q20
                                        let q22 := log (ParamV.P u ^ 200)
                                        let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q22
                                        let q24 := (ParamV.P u ^ 200)⁻¹
                                        let q25 := log q24
                                        let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q25
                                        let q27 := q23 + q26
                                        let q28 := log (q14 ^ 100)
                                        let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q28
                                        let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q15)
                                        let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q17) + q30
                                        let q32 := q29 + q31
                                        let q33 := q27 + q32
                                        let q34 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q3)
                                        let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 q34
                                        let q36 := q35 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q37 := log q4
                                        let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q37
                                        let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q3)
                                        let q40 := q39 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                        let q41 := q38 + q40
                                        let q42 := q36 + q41
                                        let q43 := q33 + q42
                                        have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q21
                                        let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q17 + q16
                                        let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811822080 q17 + q16
                                        let q47 := q46 + q13
                                        have q48 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 210
                                          (q45 + q13 + q43) (q47 + q43) q17 q44
                                        have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q7
                                        have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q10) _ q49
                                        have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q50
                                        have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q6 _ q51
                                        have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q52
                                        have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q53
                                        have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 210
                                        have q56 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q54 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q55)
                                        have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q10
                                        have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q7) _ q57
                                        have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q58
                                        have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q6 _ q59
                                        have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q60
                                        have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q61
                                        let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q10
                                        have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q49
                                        have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q64
                                        have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q6 _ q65
                                        have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q66
                                        have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q67
                                        have q69 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q68
                                        have q70 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_inv (ParamV.P u ^ 210 :))
                                        have q71 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q62 q69 q70
                                        have q72 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q56 q71
                                        have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q27 q32 q22
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q23 q26 q22
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q22)))
                                        let q74 := q8 + q63
                                        let q75 := q6 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q74)
                                        let q76 := q45 + q75
                                        have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q73
                                        have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449600 q17
                                        have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q78
                                        have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q79
                                        have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q80
                                        let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q22 + q26 + q32 + q42
                                        have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q81
                                        let q84 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449600 q17
                                        let q85 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q84
                                        let q86 := q85 + q16 + q75
                                        have q87 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 200
                                          (q76 + q82) (q86 + q82) q17 q83
                                        have q88 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200
                                        have q89 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q88
                                        have q90 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q87 q89
                                        have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q27 _ q32 q25
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q26 _ q23 q25
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q25)))
                                        have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q91
                                        have q93 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_inv (ParamV.P u ^ 200 :))
                                        have q94 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payNeg 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q22
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q82 q43 q86 q22 q73)) q92 q93
                                        have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 _ q16 q85 q15
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 _ _ _ q15
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 q15)))
                                        let q96 := q23 + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q25
                                        let q97 := q96 + q32
                                        let q98 := q97 + q42
                                        have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q98 _ q95
                                        let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q15
                                        let q101 := q100 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                        let q102 := q85 + q101 + q75
                                        have q103 := OAI.NumberTheory.HeckeWeil.Money.payScale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 100
                                          (q102 + q98) (q86 + q98) q15 q99
                                        have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q32 _ q96 q28
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q29 _ q31 q28
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q28)))
                                        have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q102 _ q104
                                        have q106 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 100
                                        have q107 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q103 q105 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q106)
                                        have q108 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q94 q107
                                        have q109 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q90 q108
                                        have q110 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q72 q109
                                        have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q85 q101 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q84 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                        let q112 := q96 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998554534950498560757361738807567037720648741494 q28 + q31)
                                        let q113 := q112 + q42
                                        have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q111
                                        let q115 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q84
                                        let q116 := q115 + q101
                                        let q117 := q116 + q75
                                        let q118 := q117 + q113
                                        have q119 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q118
                                          (q102 + q113) 1 q114
                                        have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q101 _ q115 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q100 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q120
                                        have q122 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q118
                                          (q115 + (q100 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q75 + q113)
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q121
                                        have q123 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q119 q122 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                        have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q40 _ q38 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q39 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q124
                                        have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q125
                                        have q127 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q126 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                        have q128 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q123 q127
                                        have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
                                        have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q129
                                        have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q6 _ q130
                                        have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q131
                                        let q133 := q112 + (q36 + (q38 + (q39 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                                        have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q132
                                        have q135 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                                        have q136 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q134 q135
                                        let q137 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q74
                                        have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 q4
                                        have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q138
                                        have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q139
                                        have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q140
                                        have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q141
                                        have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 q34
                                        have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q143
                                        have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q38 + (q39 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q144
                                        have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q145
                                        let q147 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
                                        let q148 := q116 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147 + q137)
                                        have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q146
                                        have q150 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q151 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                        have q152 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q150 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q151)
                                        have q153 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q142 q149 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q152)
                                        have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q155 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874149400 q34
                                        have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q154
                                        have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q38 + (OAI.NumberTheory.HeckeWeil.Money.scale 0
                                          (log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q156
                                        have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q157
                                        have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q158
                                        have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log q3)
                                        have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q160
                                        have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q161
                                        have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q155 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q162
                                        have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q163
                                        have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q164
                                        have q166 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 q165
                                        let q167 := q155 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q37
                                        have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log
                                          (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q168
                                        have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q169
                                        have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q170
                                        have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q171
                                        have q182 := fun (q173 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                          (q174 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                          have q176 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q173 :); have q177 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q174 :);
                                          have q180 := (fun (q175 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q178 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q177
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
                                          (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q175) :); have q179 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q176 q178 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q179 :) :);
                                          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q180 :)
                                        have q183 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q182 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                        have q184 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                        have q185 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                        have q186 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                        have q187 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                        have q188 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q187 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                        have q189 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q185 q188
                                        have q190 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q189 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                        have q191 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q184 q190
                                        have q192 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q191
                                        have q193 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q192 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                                        have q194 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q193 (Param.t_big u.base)
                                        have q195 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q194
                                        have q196 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q183 q195
                                        have q197 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q196
                                        have q198 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q172 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q197)
                                        have q199 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q153 q198
                                        have q200 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q136 q199
                                        have q201 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q128 q200
                                        have q202 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q110 q201
                                        have q203 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q147 _ q203
                                        have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q204
                                        have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q205
                                        let q207 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q37
                                        let q208 := q112 + (q167 + (q207 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                                        have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q208 _ q206
                                        let q210 := OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147 + q137
                                        let q211 := q116 + q210 + q208
                                        have q212 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q211
                                          (q148 + q208) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q209
                                        have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q210 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q115 _ q101 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q84 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
                                        have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q208 _ q213
                                        let q215 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q84
                                        let q216 := q215 + q101 + q210
                                        have q217 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q211
                                          (q216 + q208) 1 q214
                                        have q218 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q212 q217 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                        have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                        have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q3)) _ q219
                                        have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q207 _ q220
                                        have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q221
                                        have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q222
                                        have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q223
                                        have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q167 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q40 q207 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q39 _ _ q160)))
                                        have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q225
                                        have q227 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q224 q226 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q3 (@exp_pos _) q194)
                                        have q228 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q218 q227
                                        have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q143
                                        have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q207 + q40) _ q229
                                        have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q230
                                        have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q231
                                        have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 q15
                                        have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q233
                                        have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q215 _ q234
                                        have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q210 _ q235
                                        let q237 := q35 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q238 := q237 + (q207 + q40)
                                        have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q112 + q238) _ q236
                                        have q240 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q3 q151
                                        have q241 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
                                        have q242 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                        have q243 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q242 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q3 q3 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)))
                                        have q244 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q241 q243
                                        have q245 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q244 (Param.r_eq u.base)
                                        have q246 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q240 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q245)
                                        have q247 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q232 q239 q246
                                        have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q32 _ q96 q28
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q29 _ q31 q28
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q28)))
                                        have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q215 + q16 + q210) _ q248
                                        have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q210 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q215 _ q16 q17
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q84 _ _ q17
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487449600 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324370747 q17)))
                                        let q251 := q97 + q238
                                        have q252 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q250
                                        have q253 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q240 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q245)
                                        have q254 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q253
                                        have q255 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                        have q256 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q255 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q14 q14 _ _ q241 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q14 99))
                                        have q257 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                        have q258 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q256 q257
                                        have q259 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q258 (@And.left _ _ (@ParamV.P_bounds u))
                                        have q260 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q254 q259
                                        have q261 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q249 q252 q260
                                        let q262 := OAI.NumberTheory.HeckeWeil.Money.scale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q17
                                        let q263 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q262 + q16
                                        have q264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q138
                                        have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q264
                                        have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ q265
                                        have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q266
                                        have q268 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437074700 _) q267 q196
                                        have q269 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q261 q268
                                        have q270 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q247 q269
                                        have q271 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q228 q270
                                        have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q26 _ q23 q25
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q25))
                                        have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q272
                                        let q274 := q263 + (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5 + q137)
                                        have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q274 _ q273
                                        have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q276
                                        have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q277
                                        have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ q278
                                        let q280 := q33 + q238
                                        have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q280 _ q279
                                        let q282 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999931265003576171956011179109546427411895156736 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5
                                        have q283 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 1
                                          (q274 + q280) (q263 + (q282 + q137) + q280) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q281
                                        have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q137 _ q282 q10
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q74 q11 _ q10
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q63 _ q8 q10 q57)))
                                        have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q280 _ q284
                                        have q286 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q283 q285
                                        have q287 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24
                                        have q288 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) 1
                                        have q289 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (ParamV.P u ^ 200 :)
                                        have q290 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q254 q259
                                        have q291 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200 q290
                                        have q292 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q289 q291
                                        let q294 := -q9
                                        let q296 := 1 + q294
                                        let q298 := -q24
                                        let q300 := 1 + q298
                                        let q302 := q300 + q9
                                        let q305 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q9
                                        let q306 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q298 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q300
                                        let q307 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q24 + q306
                                        let q308 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q294 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q296
                                        let q309 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q302
                                        have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q9)
                                        have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q308 _ q310
                                        have q312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q307 _ q311
                                        have q313 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q312
                                        let q314 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q9 + q309
                                        have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q294
                                        have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q296) _ q315
                                        have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q314 _ q316
                                        have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q307 _ q317
                                        have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q24) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
                                        have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q306 _ q320
                                        have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q314 + q308) _ q321
                                        have q323 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q322 q318
                                        have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q24 + q306) _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q308 _ q314 q296 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q296 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q296)))
                                        let q326 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q294 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q296
                                        let q327 := q314 + q326
                                        have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q298
                                        have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q300) _ q328
                                        have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q24) _ q329
                                        have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q327 _ q330
                                        have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q24)
                                        have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q298 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q300) _ q332
                                        have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q327 _ q333
                                        have q335 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q334
                                        have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q300
                                        have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q298) _ q340
                                        have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q24) _ q341
                                        have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q327 _ q342
                                        have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q24) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
                                        have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q298 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q300) _ q344
                                        have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q327 _ q345
                                        let q347 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q24
                                        have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q300) _ q328
                                        have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q347 _ q348
                                        have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q327 _ q349
                                        have q351 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q346 q350
                                        have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q347 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q298 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q300)) _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q314 q326 q302 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q309 _ q302 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q302)))
                                        let q355 := q347 + q306
                                        have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q302) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q9)
                                        have q357 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q356
                                        have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ q357
                                        have q359 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q300 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q306 q347 q300
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q300 q340))) q358
                                        have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q296
                                        have q364 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q294) _ q363
                                        have q365 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q9 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q302) _ q364
                                        have q366 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ q365
                                        have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q302
                                        have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q9) _ q367
                                        have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q308 _ q368
                                        have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ q369
                                        have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q308 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q305 _ q309 q9
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q9)))
                                        let q373 := q305 + q309 + q308
                                        have q374 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q355 + q373) (q355 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q9 + q309 + q308)) q9 q372
                                        have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q373 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q347 _ q306 q24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q24
                                          (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q24)))
                                        have q382 := fun (q293 : q294 = q294) (q295 : q296 = q296) (q297 : q298 = q298) (q299 : q300 = q300) (q301 : q302 = q302) (q303 : q296 < q302) =>
                                          have q319 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q318 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q293) :);
                                          have q325 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q323 q324 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q295) :); have q336 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q297 :);
                                          have q337 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q331 q335 q336 :); have q338 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q325 q337 :);
                                          have q339 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q319 q338 :); have q352 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q299 :);
                                          have q353 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q343 q351 q352 :); have q360 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q301 :);
                                          have q361 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q354 q359 q360 :); have q362 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q353 q361 :);
                                          have q371 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q366 q370 q303 :); have q380 := (fun (q304 : q305 ≤ q24) =>
                                          have q376 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q374 q375 q304 :); have q377 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q371 q376 :);
                                          have q378 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q362 q377 :); have q379 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q339 q378 :);
                                          (OAI.NumberTheory.HeckeWeil.Money.crash _ q379 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q380 :)
                                        have q383 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q294
                                        have q384 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q296
                                        have q385 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q298
                                        have q386 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q300
                                        have q387 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q302
                                        have q388 := OAI.NumberTheory.HeckeWeil.Money.Translate.rsub 1 ((ParamV.P u ^ 200)⁻¹ :)
                                        have q389 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 200
                                        have q390 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199
                                        have q391 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q257 q390
                                        have q392 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199
                                        have q393 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q391 q392
                                        have q394 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q389 q393
                                        have q395 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q394
                                        have q396 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q395
                                        have q397 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q396
                                        have q398 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q388 q397
                                        have q399 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 210
                                        have q400 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 209
                                        have q401 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q257 q400
                                        have q402 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 209
                                        have q403 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q401 q402
                                        have q404 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q399 q403
                                        have q405 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q404
                                        have q406 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q398 q405
                                        have q407 := OAI.NumberTheory.HeckeWeil.Money.Translate.rsub 1 (loss u)
                                        have q408 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q405
                                        have q409 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q408
                                        have q410 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (1 + -(ParamV.P u ^ 210)⁻¹ :) _ q407 q409
                                        have q411 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q2 _ _ _ q406 q410
                                        let q417 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q11
                                        let q418 := q263 + (q282 + q417)
                                        have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q418 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q238 q33 q37
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q41 _ q237 q37
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q38 q207 q40 q37 q168)))
                                        have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q31 _ q29 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q30 _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        let q421 := q237 + q41
                                        have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q421 _ q420
                                        have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q418 _ q422
                                        have q424 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q15
                                        have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q34) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
                                        have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q15) _ q428
                                        have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q15) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q147 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q34))
                                        have q436 := fun (q425 : q34 = q4) (q426 : q34 ≤ q15) => have q431 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q429 q430 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q425) :);
                                          have q434 := (fun (q427 : q15 < q4) => have q432 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q34 q15 q430
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q15)) q426) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q15 q4
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q15)) q429 q427) :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q431 q432 :);
                                          (OAI.NumberTheory.HeckeWeil.Money.crash _ q433 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q434 :)
                                        have q437 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q436 q152 q246
                                        have q438 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) _ _ _ q424 q196 q437
                                        have q439 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q419 q423 q438
                                        have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3538256051243918143092169168075525862719488 _ q282 q417 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3538256051243918143092169168075525862719488 _ _ q5 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 3538256051243918143092169168075525862719488 _)))
                                        let q442 := q33 + q421
                                        have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q442 _ q441
                                        let q444 := q263 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5 + q417)
                                        have q445 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (q444 + q442) (q418 + q442) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q443
                                        have q446 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q445 q423
                                        have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q31 _ q29 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q30 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q421 _ q447
                                        have q449 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q444 _ q448
                                        have q450 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
                                        let q452 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q15
                                        have q454 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q15
                                        have q459 := fun (q451 : 0 < q452) => have q457 := (fun (q453 : q15 ≤ 0) => have q455 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q454 q453 :);
                                          (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q455 q451 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q457 :)
                                        let q461 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q452
                                        let q462 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q15
                                        let q467 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q34
                                        let q468 := q100 + q461 + q467
                                        have q469 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q468 (q462 + q461 + q467) q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q15
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q100 q462 q461 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q15)))
                                        have q470 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q468 (q100 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q452 + q467) q452 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q467 q452
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q461 _ q100 q452 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q452)))
                                        have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q4
                                        have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q34) _ q472
                                        have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q100 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q452) _ q473
                                        have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q100 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q452) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q147 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q34))
                                        have q485 := fun (q460 : q461 = q462) (q463 : q34 = q4) (q464 : q34 ≤ q15) (q465 : 0 < q4) => have q471 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q469 q470
                                          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q460) :); have q476 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q475 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q463) :);
                                          have q477 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q471 q476 :); have q478 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q475
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q100 q462 _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q15))) q464 :);
                                          have q483 := (fun (q466 : q452 ≤ 0) => have q479 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q467 q452
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q461 _ q462 q452 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q452))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q466 :);
                                          have q480 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q467 _ q4 q473) q465) q479 :); have q481 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q478 q480 :);
                                          have q482 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q477 q481 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q482 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q483 :)
                                        have q486 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q15
                                        have q487 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q485 q486 q152 q246 q196
                                        have q488 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q459 q487
                                        let q495 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q17
                                        let q496 := q495 + q100
                                        let q497 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q28
                                        let q498 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q4 + (q497 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q34)
                                        let q499 := q495 + q462
                                        let q500 := q499 + q498
                                        have q501 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q496 + q498) q500 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q15
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q100 q462 _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q15)))
                                        have q502 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q34) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q28)
                                        have q503 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q4) _ q502
                                        have q504 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q496 _ q503
                                        have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q34
                                        have q507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q28) _ q506
                                        have q508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q147 _ q507
                                        have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q496 _ q508
                                        let q514 := q495 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q15
                                        have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q147 q28 q502)
                                        have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q15) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17)
                                        have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q147 + (q497 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q34)) _ q516
                                        have q519 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 2 q17 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q15 + (q147 + (q497 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q34)))
                                        have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q497 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q34) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q4)
                                        have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q17 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q15) _ q520
                                        have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q15
                                        have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q495 _ q523
                                        have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q498 _ q524
                                        have q526 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q514 + q498) q500 q15 q525
                                        have q533 := fun (q489 : q28 = q462) (q490 : q34 = q4) (q491 : q34 ≤ q15) (q492 : q28 ≤ q17) (q493 : 0 < q4) => have q505 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q501 q504
                                          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q489) :); have q510 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q496 q4
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q147 _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q4))) q509 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q490) :);
                                          have q511 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q509 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q496 _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q100 _ q495 q15
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q15))) q491 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q510 q511 :);
                                          have q513 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q505 q512 :); have q518 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q515 q517 q492 :);
                                          have q522 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q519 q521 q493 :); have q531 := (fun (q494 : q17 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q15) =>
                                          have q527 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q514 _ q498 q17 q516) q526 q494 :);
                                          have q528 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q522 q527 :); have q529 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q518 q528 :);
                                          have q530 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q513 q529 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q530 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q531 :)
                                        have q534 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q533 q106 q152 q246 q260 q196
                                        have q535 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q15) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q15 _ q424 6) _ _ _ q450 q488 q534
                                        have q536 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q446 q449 q535
                                        let q537 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5
                                        let q538 := q537 + q417
                                        have q539 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                        have q540 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q262 _ q539
                                        have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q540
                                        have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q538 _ q541
                                        let q543 := q27 + (q29 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log q17) + q30)) + q421
                                        have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q543 _ q542
                                        have q545 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q442 _ _ _ q448) q544
                                        have q546 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ q537 q417 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ q5 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 75482795759870253719299608918944551738015744 _)))
                                        have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q543 _ q546
                                        let q548 := q444 + q543
                                        have q549 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q548 (q263 + q538 + q543) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q547
                                        have q550 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q549
                                        have q551 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q545 q550
                                        have q552 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q262 + q16 + q538 + q442) q548
                                          (log q17 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q551
                                        have q553 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 1733 q17
                                        have q554 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q553
                                        have q555 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q554
                                        have q556 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q538 _ q555
                                        have q557 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q442 _ q556
                                        let q564 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q4 + (q497 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q34)
                                        let q565 := q499 + q564
                                        have q566 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q496 + q564) q565 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q496 q499 _ q15
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q100 q462 q495 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q15)))
                                        have q568 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q34
                                        have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q28) _ q568
                                        have q570 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q147 _ q569
                                        have q571 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q496 _ q570
                                        let q576 := q495 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q15
                                        have q577 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q34) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q28)
                                        have q578 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q147 _ q577
                                        have q579 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q576 _ q578
                                        have q580 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q15) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17)
                                        have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q147 + (q497 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q34)) _ q580
                                        have q583 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 2 q17 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q15 + (q147 + (q497 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q34)))
                                        have q584 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q497 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q34) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q4)
                                        have q585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q17 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q15) _ q584
                                        have q587 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q15
                                        have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q495 _ q587
                                        have q589 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q564 _ q588
                                        have q590 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q576 + q564) q565 q15 q589
                                        have q597 := fun (q558 : q28 = q462) (q559 : q34 = q4) (q560 : q34 ≤ q15) (q561 : q28 ≤ q17) (q562 : 0 < q4) => have q567 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q566
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q564 _ q496 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q497 _ _ q28
                                          (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q28)))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q558) :); have q572 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q496 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q147 _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q4))) q571
                                          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q559) :); have q573 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q571 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q496 _ _ q15
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q100 _ q495 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q15))) q560 :);
                                          have q574 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q572 q573 :); have q575 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q567 q574 :);
                                          have q582 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q579 q581 q561 :); have q586 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q583 q585 q562 :); have q595 := (fun
                                          (q563 : q17 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q15) => have q591 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q576 _ q564 q17 q580) q590 q563 :); have q592 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q586 q591 :);
                                          have q593 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q582 q592 :); have q594 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q575 q593 :);
                                          (OAI.NumberTheory.HeckeWeil.Money.crash _ q594 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q595 :)
                                        have q598 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q597 q106 q152 q246 q260 q196
                                        have q599 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q15) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q15 _ q424 5) _ _ _ q450 q488 q598
                                        have q600 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q450 128 q599
                                        have q601 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q552 q557 q600
                                        have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q442 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q538 q46 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q12 q417 q537 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q11 _ q129)))
                                        have q603 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 1179418683747972714364056389358508620906496
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q604 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q603
                                        have q605 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q604
                                        have q606 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q605
                                        have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q442 _ q606
                                        have q608 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q46 + (q537 + q12) + q442) (q47 + q442) (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q607
                                        have q609 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q35 _ q154)
                                        have q610 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q609
                                        have q611 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q610
                                        have q612 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q608 q611
                                        have q613 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q614 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q613 2
                                        let q627 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q7
                                        let q628 := OAI.NumberTheory.HeckeWeil.Money.scale 17724000 q34
                                        let q629 := OAI.NumberTheory.HeckeWeil.Money.scale 177240 q28 + q628
                                        let q630 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q25 + q629
                                        let q631 := q627 + (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q22) + q630
                                        have q632 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3722040 q17
                                        have q633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q632
                                        let q634 := OAI.NumberTheory.HeckeWeil.Money.scale 17724000 q15
                                        let q635 := OAI.NumberTheory.HeckeWeil.Money.scale 17724000 q4
                                        let q636 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q635
                                        let q637 := q634 + q636
                                        have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q637 _ q633
                                        have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q638
                                        let q640 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q17 + q637
                                        have q641 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 210 (q640 + q631)
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q17 + q637 + q631) q17 q639
                                        have q642 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q7
                                        have q643 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q22) _ q642
                                        have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q630 _ q643
                                        have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q640 _ q644
                                        have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q10
                                        have q648 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q22) _ q647
                                        have q649 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q7) _ q648
                                        have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q630 _ q649
                                        have q651 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q640 _ q650
                                        have q652 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q63 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q22) _ q642
                                        have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q630 _ q652
                                        have q654 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q640 _ q653
                                        have q655 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q654
                                        have q658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q630 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q627 q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q63 q22
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q22)))
                                        have q659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q640 _ q658
                                        let q660 := q627 + (q63 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q22) + q630
                                        have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3544800 q17
                                        have q662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q661
                                        have q663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q637 _ q662
                                        have q664 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q660 _ q663
                                        let q665 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3544800 q17
                                        let q666 := q665 + q637
                                        have q667 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 200 (q640 + q660) (q666 + q660) q17 q664
                                        let q672 := q627 + (q63 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q22)
                                        have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q629 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q25))
                                        have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q666 _ q673
                                        let q676 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q25
                                        let q677 := q672 + (q676 + q629)
                                        have q678 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724000 _ q637 q665 q15
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724000 q100 q634 q636 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724000 q15)))
                                        let q679 := q665 + (q100 + q636)
                                        have q680 := OAI.NumberTheory.HeckeWeil.Money.payScale 177240 100 (q679 + q677) (q666 + q677) q15 q678
                                        have q681 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240 q629 _ q676 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177240 _ _ q628 q28
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177240 177240 q28)))
                                        have q682 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q679 _ q681
                                        have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q665 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724000 _ q636 q100 q4
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724000 q147 q635 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724000 q4)))
                                        let q685 := OAI.NumberTheory.HeckeWeil.Money.scale 354480 q28
                                        let q686 := q672 + (q676 + (q685 + q628))
                                        have q687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q686 _ q684
                                        have q688 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724000 _ _ q676 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724000 q628 _ q685 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724000 17724000 q34)))
                                        let q689 := q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147)
                                        let q690 := q665 + q689
                                        have q691 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q690 _ q688
                                        let q696 := q672 + (q676 + (q685 + OAI.NumberTheory.HeckeWeil.Money.scale 35448000 q34))
                                        have q697 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q696 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q665 q689 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
                                        let q698 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3544800 q17
                                        let q699 := q698 + q689 + q696
                                        have q700 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q699 (q690 + q696) 1 q697
                                        have q701 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q702 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q147 _ q701
                                        have q703 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q702
                                        have q704 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q698 _ q703
                                        have q705 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q696 _ q704
                                        have q706 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q699 (q698 + (q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147)) + q696) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q705
                                        have q708 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724000 q15
                                        have q709 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147) _ q708
                                        have q710 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q698 _ q709
                                        have q711 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q686 _ q710
                                        have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3544800 177240 q17
                                        have q714 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q713
                                        have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q634 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147)) _ q714
                                        have q716 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q715
                                        let q720 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q17
                                        have q721 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724000 q4
                                        have q722 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q721
                                        have q723 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ q722
                                        have q724 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q720 _ q723
                                        have q725 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q724
                                        have q727 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q635 _ q727
                                        have q729 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ q728
                                        have q730 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q720 _ q729
                                        let q731 := q672 + q630
                                        have q732 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q731 _ q730
                                        let q733 := q720 + (q634 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q635))
                                        let q734 := q720 + (q634 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q635))
                                        have q735 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q733 + q731) (q734 + q731) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q732
                                        have q736 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q734 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q672 _ q630 q10
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q627 q10 q648))
                                        have q737 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q735 q736
                                        have q739 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q720 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q636 _ q634 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q635 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
                                        have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q739
                                        have q741 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q720 + q637 + q631) (q734 + q631) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q740
                                        have q742 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q720 _ q637 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
                                        have q750 := fun (q615 : q7 = OAI.NumberTheory.HeckeWeil.Money.scale 210 q17) (q616 : q10 = -q7) (q617 : q22 = OAI.NumberTheory.HeckeWeil.Money.scale 200 q17) (q618 : q25 = -q22) (q619 : q28 = q462)
                                          (q620 : q34 = q4) (q621 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q622 : q34 ≤ q15)
                                          (q623 : q28 ≤ q17) (q624 : 0 < q4) (q625 : q25 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q10) =>
                                          have q646 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q641 q645 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q615) :); have q656 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q616 :);
                                          have q657 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q651 q655 q656 :); have q668 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q617 :);
                                          have q669 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q659 q667 q668 :); have q670 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q657 q669 :);
                                          have q671 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q646 q670 :); have q675 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payNeg 17724 _ _ q22
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q660 _ q666 q22 q658)) q674 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q618) :);
                                          have q683 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q680 q682 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q619) :);
                                          have q692 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q687 q691 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q620) :);
                                          have q693 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q683 q692 :); have q694 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q675 q693 :);
                                          have q695 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q671 q694 :); have q707 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q700 q706 q621 :);
                                          have q712 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724000 q686 q696 _ q34 q688) q711 q622 :);
                                          have q717 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177240 q677 q686 _ q28 q681) q716 q623 :);
                                          have q718 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q712 q717 :); have q719 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q707 q718 :);
                                          have q726 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724000 _) q725 q624 :); have q738 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q677 _ q25 q673) q737 q625 :); have q748 := (fun (q626 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q743 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q741 q742 q626 :);
                                          have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q738 q743 :); have q745 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q726 q744 :);
                                          have q746 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q719 q745 :); have q747 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q695 q746 :);
                                          (OAI.NumberTheory.HeckeWeil.Money.crash _ q747 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q748 :)
                                        have q759 := fun (q1 : ¬q2 ≤ 1 - loss u) => have q412 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q411 q1 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q412 :);
                                          have q414 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q382 q383 q384 q385 q386 q387 q413 :); have q415 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q287 _ q305 _ q288 q292 q414 :);
                                          have q416 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q275 q286 q415 :); have q440 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q416 q439 :);
                                          have q751 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q750 q55 (log_inv (ParamV.P u ^ 210 :)) q88 (log_inv
                                          (ParamV.P u ^ 200 :)) q106 q152 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q246 q260 q196 q415 :); have q752 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q614 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q751 :); have q753 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q602 q612 q752 :);
                                          have q754 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q601 q753 :); have q755 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q536 q754 :);
                                          have q756 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q440 q755 :); have q757 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q271 q756 :);
                                          have q758 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q202 q757 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q758 :)
                                        exact Classical.byContradiction q759)) (by positivity)

lemma switch_fraction :
    (u.f + loss u) * (ell u : ℝ) ^ u.dim ≤ (ordSw u : ℝ) ^ u.dim := by
  rw [← freq_identity]
  exact mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : ℝ := Nat.cast u.base.t
                                        let q3 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q2
                                        let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (log 1)
                                        let q5 : ℝ := Nat.cast (Param.r u.base)
                                        let q6 := log (q5 ^ 100)
                                        let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q6
                                        let q8 := log (ParamV.P u)⁻¹
                                        let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q8
                                        let q10 := q7 + q9
                                        let q11 := q4 + q10
                                        let q12 := log q5
                                        have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q12
                                        have q14 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q13
                                        have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q14
                                        have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q15
                                        let q17 := q5 ^ 100 * (ParamV.P u)⁻¹
                                        let q18 := log q17
                                        let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q18
                                        let q20 := q5 ^ 60
                                        let q21 := log q20
                                        let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21
                                        let q23 := q19 + q22
                                        let q24 := (ParamV.P u)⁻¹ * q20
                                        let q25 := log q24
                                        let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25
                                        let q27 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q2)
                                        let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q27
                                        let q29 := q26 + q28
                                        let q30 := q23 + q29
                                        let q31 := log q3
                                        let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q31
                                        let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q32
                                        let q34 := log q2
                                        let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q34
                                        let q36 := q35 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                        let q37 := q33 + q36
                                        let q38 := q30 + q37
                                        have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q16
                                        let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q12
                                        let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q40 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q12
                                        let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        have q44 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 100
                                          (q41 + q11 + q38) (q43 + q11 + q38) q12 q39
                                        have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q10 _ q4 q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q7 _ q9 q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q6)))
                                        have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q45
                                        have q47 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q5 100
                                        have q48 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q46 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q47)
                                        have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q37 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q23 q29 q21
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q22 q19 q21
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21)))
                                        let q50 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q6 + q9
                                        let q51 := q4 + q50
                                        let q52 := q41 + q51
                                        have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ q49
                                        have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 510423550381407695195061911147652317183999999999999999999999999999999999999999999999999999999999995451309488421047183499686272616581610183065600 q12
                                        have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q54
                                        have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q55
                                        have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q56
                                        let q58 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q21
                                        let q59 := q19 + q58
                                        let q60 := q59 + q29
                                        let q61 := q60 + q37
                                        have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q57
                                        let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999999999999999999999999999999999999999999999999999995451309488421047183499686272616581610183065600 q12
                                        let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q63 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q51 + q61
                                        have q65 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 60
                                          (q52 + q61) q64 q12 q62
                                        have q66 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q5 60)
                                        have q67 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q65 q66
                                        have q68 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q48 q67
                                        have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                        have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q69
                                        have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q70
                                        have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q71
                                        have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q72
                                        let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q63
                                        let q75 := q74 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q76 := q75 + q51
                                        let q77 := q76 + q61
                                        have q78 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q77 q64 1 q73
                                        have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                        have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q79
                                        have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q80
                                        have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q81
                                        have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q82
                                        have q84 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q77 (q74 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q51 + q61)
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q83
                                        have q85 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q78 q84 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                        have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q60 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q36 _ q33 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q35 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q86
                                        have q88 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q83 q87 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                        have q89 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q85 q88
                                        have q90 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q68 q89
                                        have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q4 _ q50 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        let q92 := q35 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                        let q93 := q33 + q92
                                        let q94 := q60 + q93
                                        have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q91
                                        have q96 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                                        have q97 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q95 q96
                                        have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q3
                                        have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q98
                                        have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q99
                                        have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q100
                                        have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q101
                                        have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q29 _ q59 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q28 _ q26 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q27)))
                                        let q104 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3
                                        let q105 := q104 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)
                                        have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q75 + (q105 + q50)) _ q103
                                        have q107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                        have q109 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q107 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q108)
                                        have q110 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q102 q106 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q109)
                                        have q111 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q97 q110
                                        have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q6
                                        let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
                                        have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q112
                                        have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q105 _ q114
                                        have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q115
                                        let q117 := OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422911999999999999999999999999999999999999999999999999999999999993935079317894729577999581696822108813577420800 q27
                                        let q118 := q59 + (q26 + q117) + q93
                                        have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q116
                                        have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q50 q105 q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q113 q9 _ q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q8)))
                                        have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q120
                                        have q122 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q119 q121
                                        have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q26 + q117) _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q19 _ q58 q18
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q18))
                                        have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q123
                                        let q125 := q75 + (q105 + (q7 + q113))
                                        have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q124
                                        have q127 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q2 q108
                                        have q128 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                        have q129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q128 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q2 q2 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)))
                                        have q130 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q129
                                        have q131 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q130 (Param.r_eq u.base)
                                        have q132 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q127 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q131)
                                        have q133 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q132
                                        have q134 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (ParamV.P u)
                                        have q135 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                        have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q135 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q5 99))
                                        have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                        have q138 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q136 q137
                                        have q139 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q138 (@And.left _ _ (@ParamV.P_bounds u))
                                        have q140 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q133 q139
                                        have q141 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q134 q140
                                        have q142 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q133 q141
                                        have q143 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q142
                                        have q144 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q126 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q143)
                                        let q145 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q18
                                        have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q145 + q58) _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q26 q117 q25
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25))
                                        have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q146
                                        have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q147
                                        have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q10 q105 q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q113 q9 q7 q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q8)))
                                        let q150 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q25
                                        let q151 := q150 + q117
                                        have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q145 + q58 + q151 + q93) _ q149
                                        have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q151 q21
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q58 q22 q145 q21
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21)))
                                        let q154 := q105 + q10
                                        let q155 := q75 + q154
                                        have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q153
                                        have q157 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q152 q156
                                        have q158 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 60 q132
                                        have q159 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q141 q158
                                        have q160 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q159
                                        have q161 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q160
                                        have q162 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q148 q157 q161
                                        have q163 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q144 q162
                                        have q164 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q111 q163
                                        have q165 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q90 q164
                                        let q166 := q145 + q22
                                        let q167 := q166 + q151
                                        let q168 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q34 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                        have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q169
                                        have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q170
                                        have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q171
                                        have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q172
                                        have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q34
                                        have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q174
                                        have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q175
                                        have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q176
                                        have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q177
                                        have q179 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q173 q178
                                        have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q31
                                        have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q180
                                        have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q181
                                        have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q182
                                        have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q183
                                        have q194 := fun (q185 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                          (q186 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                          have q188 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q185 :); have q189 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q186 :);
                                          have q192 := (fun (q187 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q189
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
                                          (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q187) :); have q191 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q188 q190 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q191 :) :);
                                          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q192 :)
                                        have q195 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q194 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                        have q196 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                        have q197 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                        have q198 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                        have q199 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                        have q200 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q199 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                        have q201 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q197 q200
                                        have q202 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q201 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                        have q203 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q196 q202
                                        have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q203
                                        have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q204 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                        have q206 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q205 (Param.t_big u.base)
                                        have q207 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q206
                                        have q208 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q195 q207
                                        have q209 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q208
                                        have q210 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q179 q184 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q209)
                                        have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q211
                                        have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q212
                                        have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q213
                                        let q215 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q31
                                        let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q215
                                        let q217 := q167 + (q216 + q168)
                                        have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q217 _ q214
                                        let q219 := q74 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q154 + q217
                                        have q220 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q219
                                          (q155 + q217) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q218
                                        have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                        have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q221
                                        have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q222
                                        have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q223
                                        have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q217 _ q224
                                        let q226 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q63 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q154
                                        have q227 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q219
                                          (q226 + q217) 1 q225
                                        have q228 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q220 q227 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                        have q229 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q210 q228
                                        have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q168 q216 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q230
                                        have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q167 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q36 q216 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q35 _ q34 q174)))
                                        have q233 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q231 q232 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q2 (@exp_pos _) q206)
                                        let q234 := q216 + q36
                                        have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 _ q151 q166 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q28 q117 q150 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q27)))
                                        have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q226 _ q235
                                        have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 510423550381407695195061911147652317183999999999999999999999999999999999999999999999999999999999995451309488421047183499686272616581610183065600 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q12
                                        have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ q237
                                        have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q238
                                        have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q239
                                        let q241 := q150 + q28
                                        let q242 := q166 + q241 + q234
                                        have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q240
                                        have q244 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q127 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q131)
                                        have q245 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q243 q244
                                        have q246 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q233 q245
                                        have q247 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q229 q246
                                        let q248 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q42
                                        let q249 := q248 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788708667 q105 _ q10 q3
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788708667 q104 _ _ q3
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788708667 q3)))
                                        have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q250
                                        have q252 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payZero 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788708667 _) q251 q208
                                        have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q18
                                        have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q253
                                        have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q254
                                        have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q255
                                        let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788708667 q3
                                        let q258 := q257 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q10
                                        let q259 := q249 + q258
                                        have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q259 _ q256
                                        have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q261
                                        have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q262
                                        have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q263
                                        let q265 := q23 + q241 + q234
                                        have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q265 _ q264
                                        let q267 := q248 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q268 := q267 + q258
                                        have q269 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1
                                          (q259 + q265) (q268 + q265) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q266
                                        have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25
                                        have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q270
                                        have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q271
                                        have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q272
                                        have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q268 _ q273
                                        have q275 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q269 q274
                                        have q276 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
                                        let q278 := (ParamV.P u ^ 210)⁻¹
                                        let q279 := q24 + q278
                                        let q282 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q278
                                        let q284 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q24
                                        have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q279 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q17) _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q284 _ q282 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q24))
                                        have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q278
                                        let q287 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q24
                                        have q288 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q287 _ q286
                                        have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q279 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q17) _ q288
                                        have q290 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q285 q289
                                        have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q279) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q17)
                                        have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q287 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q278) _ q293
                                        have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q279
                                        have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q17) _ q295
                                        have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q287 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q278) _ q296
                                        let q300 := q287 + q282
                                        let q301 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q279
                                        let q302 := q301 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
                                        have q303 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q300 + q302) (q287 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q278 + q302) q278
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q278 q288)
                                        have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q300 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q301 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17))
                                        let q306 := q301 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q17
                                        have q307 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q284 + q282 + q306) (q300 + q306) q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q300 _ q24
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q284 q287 q282 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q24)))
                                        have q313 := fun (q277 : q279 = q279) (q280 : q17 < q279) (q281 : q282 ≤ q17) => have q291 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q277 :);
                                          have q292 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q279 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q279
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q279))) q290 q291 :); have q298 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q294 q297 q280 :);
                                          have q299 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q292 q298 :); have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q304 q281 :); have q311 := (fun (q283 : q284 ≤ q17) =>
                                          have q308 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q307 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q306 _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q301 q17
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17))) q283 :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q305 q308 :);
                                          have q310 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q299 q309 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q310 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q311 :)
                                        have q314 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q279
                                        have q315 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (ParamV.X u ^ 60 :) (ParamV.P u)
                                        have q316 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 60
                                        have q317 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 60)))) _ q316 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q20
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 59))
                                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q5 59))
                                        have q318 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr ((ParamV.P u)⁻¹)
                                        have q319 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q317 q318
                                        have q320 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q20 ((ParamV.P u)⁻¹)
                                        have q321 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q319 q320
                                        have q322 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q315 q321
                                        have q323 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 210
                                        have q324 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 209
                                        have q325 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q137 q324
                                        have q326 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 209
                                        have q327 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q325 q326
                                        have q328 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q323 q327
                                        have q329 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q328
                                        have q330 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q322 q329
                                        have q331 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le (ParamV.f u + loss u) _ _ _ q330 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q17
                                          (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q136 q318))
                                        let q335 := log q278
                                        let q336 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q335
                                        have q342 := fun (q334 : q336 ≤ q18) (q337 : 0 < q17) => have q340 := (fun (q338 : q17 < q282) => OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ q17 q18 q276 _ q282 q336 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q278 q335
                                          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q278) 1) q337 q338) q334 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q340 :)
                                        let q344 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q12
                                        let q345 := log (ParamV.P u)
                                        let q346 := log (ParamV.P u ^ 210)
                                        let q347 := q6 + q8
                                        let q349 := q31 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        let q368 := OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q3
                                        let q369 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q368
                                        let q370 := OAI.NumberTheory.HeckeWeil.Money.scale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q6
                                        let q371 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q370
                                        let q372 := q369 + q371
                                        let q373 := OAI.NumberTheory.HeckeWeil.Money.scale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q345
                                        let q374 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q373
                                        have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q12
                                        have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q375
                                        have q377 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q374 _ q376
                                        have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q372 _ q377
                                        let q379 := q9 + q19
                                        let q380 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q346
                                        let q381 := q380 + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q335
                                        let q382 := q379 + q381
                                        let q383 := OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q27
                                        let q384 := q383 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q385 := q32 + q36
                                        let q386 := q384 + q385
                                        let q387 := q382 + q386
                                        have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q378
                                        let q389 := q40 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                        let q390 := q374 + q389
                                        let q391 := OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q12 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                        let q392 := q374 + q391
                                        let q393 := q392 + q372
                                        have q394 := OAI.NumberTheory.HeckeWeil.Money.payScale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 100
                                          (q390 + q372 + q387) (q393 + q387) q12 q388
                                        have q395 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q390 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q371 _ q369 q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q370 _ _ q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q6)))
                                        have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q395
                                        let q398 := OAI.NumberTheory.HeckeWeil.Money.scale 3572964852669853866365433378033566220287999999999999999999999999999999999999999999999999999999999968159166418947330284497803908316071271281459200 q6
                                        let q399 := q369 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q398)
                                        have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q374 _ q389 q345
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q373 _ _ q345
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q345)))
                                        have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q400
                                        have q402 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q401
                                        have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q379 _ q381 q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q9 _ q19 q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q8)))
                                        let q404 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1794989485507950394769301054202577315430399999999999999999999999999999999999999999999999999999999984003771700947349261973896725368311995810447360 q345 + q389 + q399
                                        have q405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ q403
                                        have q408 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q345
                                        have q409 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q408
                                        have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q389 _ q409
                                        have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _ q410
                                        let q412 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q8 + q19
                                        let q413 := q412 + q381 + q386
                                        have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q413 _ q411
                                        let q415 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q345
                                        let q416 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q415 + q389 + q399
                                        have q417 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 210
                                          (q416 + q413) (q404 + q413) q345 q414
                                        have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q381 _ q412 q346
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q380 _ _ q346
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q346)))
                                        have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ q418
                                        have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q335
                                        have q422 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q346) _ q421
                                        have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q412 _ q422
                                        have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _ q423
                                        have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ q424
                                        have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q346
                                        let q427 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q335
                                        have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q427 _ q426
                                        have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q412 _ q428
                                        have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _ q429
                                        have q431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ q430
                                        have q432 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q431
                                        let q437 := q380 + q427
                                        let q438 := q412 + q437
                                        let q439 := q438 + q386
                                        have q440 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q439 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q399 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q389 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q415 _ q69)))
                                        let q441 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q415
                                        let q442 := q441 + q389
                                        let q443 := q442 + q399
                                        let q444 := q443 + q439
                                        have q445 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q444
                                          (q416 + q439) 1 q440
                                        have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q439 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q442 _ q399 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q389 _ q441 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q40 _ q79)))
                                        have q447 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q444
                                          (q441 + (q40 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q399 + q439)
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q446
                                        have q449 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q384 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q36 q92 q32 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q35 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        have q450 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q438 _ q449
                                        have q451 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q443 _ q450
                                        have q454 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
                                        have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q398 _ q454
                                        have q456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q369 _ q455
                                        have q457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q456
                                        let q458 := q32 + q92
                                        let q459 := q438 + (q384 + q458)
                                        have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ q457
                                        have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q3
                                        have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q462
                                        have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q398) _ q463
                                        have q465 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q464
                                        have q466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ q465
                                        have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q438 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q384 _ q458 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q383 _ _ q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q27)))
                                        let q468 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q104
                                        let q469 := q442 + (q468 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q398))
                                        have q470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q469 _ q467
                                        have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3564457793496830404778849012847772015001599999999999999999999999999999999999999999999999999999999968234977927473646164772809137105794911111741440 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q6
                                        have q473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q472
                                        have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q468 _ q473
                                        have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q474
                                        let q476 := q379 + q437
                                        let q477 := OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999996815916641894733028449780390831607127128145920000 q27
                                        let q478 := q477 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q479 := q478 + q458
                                        have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q476 + q479) _ q475
                                        have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q437 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q9 _ q19 q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q8))
                                        have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q479 _ q481
                                        have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q469 _ q482
                                        have q484 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q480 q483
                                        let q485 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                          (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3564457793496830404778849012847772015001599999999999999999999999999999999999999999999999999999999968234977927473646164772809137105794911111741440 q6
                                        let q486 := q442 + (q468 + q485)
                                        have q487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q486 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q476 _ q479 q18
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q379 _ q437 q18
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q19 q145 q9 q18 q253)))
                                        let q493 := q9 + q145 + q437
                                        have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q32 + q168) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q477 _ q169)
                                        have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q494
                                        have q496 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q486 _ q495
                                        have q497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q486 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q479 q493 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q458 q478 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q168 q92 q32 q34 q175)))
                                        have q498 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q496 q497
                                        have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q180
                                        let q500 := q477 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        have q501 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q500 _ q499
                                        have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q501
                                        have q503 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q486 _ q502
                                        let q505 := q493 + (q500 + (q215 + q168))
                                        have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q505 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ _ q442 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ q468 q485 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ _ q104 _ q211)))
                                        let q507 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q104
                                        let q508 := q507 + q485
                                        let q509 := q442 + q508 + q505
                                        have q510 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q509
                                          (q486 + q505) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q506
                                        have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q505 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q442 _ q508 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q441 _ q389 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q415 _ q221)))
                                        let q512 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q415
                                        let q513 := q512 + q389 + q508
                                        have q514 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q509
                                          (q513 + q505) 1 q511
                                        have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q500 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q168 q215 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q517
                                        have q519 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q513 _ q518
                                        have q520 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q500 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q36 q215 q34
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q35 _ q34 q174)))
                                        have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q513 _ q520
                                        have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q27
                                        have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q523
                                        have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q215 + q36) _ q524
                                        have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q525
                                        have q527 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q513 _ q526
                                        have q531 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q512 + q391) _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1777975367161903471596132323830988904857599999999999999999999999999999999999999999999999999999999984155394717999981022523907182947759275471011840 _ q485 q507 q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1777975367161903471596132323830988904857599999999999999999999999999999999999999999999999999999999984155394717999981022523907182947759275471011840 q370 _ _ q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 1777975367161903471596132323830988904857599999999999999999999999999999999999999999999999999999999984155394717999981022523907182947759275471011840 q6)))
                                        let q532 := q383 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q533 := q532 + (q215 + q36)
                                        let q534 := q493 + q533
                                        have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q534 _ q531
                                        let q536 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q370
                                        have q537 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q507 + q536) _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1777975367161903471596132323830988904857599999999999999999999999999999999999999999999999999999999984155394717999981022523907182947759275471011840 q512 _ q391 q345
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1777975367161903471596132323830988904857599999999999999999999999999999999999999999999999999999999984155394717999981022523907182947759275471011840 q415 q373 _ q345
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1777975367161903471596132323830988904857599999999999999999999999999999999999999999999999999999999984155394717999981022523907182947759275471011840 q345)))
                                        have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q534 _ q537
                                        let q540 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q373 + q391
                                        have q541 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q540 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 q507 _ q536 q3
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 q104 _ _ q3
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 q3)))
                                        have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q534 _ q541
                                        have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q533 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q379 _ q437 q18
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q19 q145 q9 q18 q253))
                                        let q546 := OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 q3
                                        let q547 := q540 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q546 + q536)
                                        have q548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q547 _ q545
                                        let q549 := q476 + q533
                                        have q550 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q549 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q540 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q536 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q546 _ q261)))
                                        let q551 := q540 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q546 + q536)
                                        have q552 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1
                                          (q547 + q549) (q551 + q549) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q550
                                        have q553 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q379 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q427 _ q380 q335 q421)
                                        have q554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q533 _ q553
                                        have q555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q551 _ q554
                                        have q556 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q552 q555
                                        let q558 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q546 + q536
                                        let q559 := q392 + q558
                                        have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q559 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q533 q382 q31
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q385 _ q532 q31
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q32 q215 q36 q31 q180)))
                                        have q561 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q558 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q374 _ q391 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q373 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        let q562 := q382 + q533
                                        have q563 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q562 _ q561
                                        have q564 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q560 q563
                                        have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q566 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q546 _ q565
                                        have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q536 _ q566
                                        have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q540 _ q567
                                        have q569 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q562 _ q568
                                        let q570 := q551 + q562
                                        have q571 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q570 (q540 + q558 + q562) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q569
                                        have q572 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q571
                                        have q573 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q564 q572
                                        let q574 := q382 + (q532 + q385)
                                        have q575 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q559 + q574) q570 q349 q573
                                        have q576 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 1733 q3
                                        have q577 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q576
                                        have q578 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q536 _ q577
                                        have q579 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q392 _ q578
                                        have q580 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ q579
                                        have q582 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q368) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q370 _ q454)
                                        have q583 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q392 _ q582
                                        have q584 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ q583
                                        have q585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q392 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ q369 q371 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q368 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496 _)))
                                        have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ q585
                                        have q587 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
                                          (q392 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q368 + q371) + q574) (q393 + q574) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q586
                                        have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q393 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q386 q382 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q532 q384 q385 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q383 _ q169)))
                                        have q589 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q587 q588
                                        have q590 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q591 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q590 2
                                        have q602 := fun (q343 : q6 = q344 → q8 = -q345 → q346 = OAI.NumberTheory.HeckeWeil.Money.scale 210 q345 → q335 = -q346 → q27 = q3 → q18 = q347 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q27 ≤ q12 → q6 ≤ q345 → 0 < q3 → q18 < q336 → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q348 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q349 ≤ q3) (q350 : q31 = log (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q34) (q351 : 0 < q3) (q352 : q18 = q347) (q353 : q6 ≤ q345) (q354 : q27 ≤ q12) (q355 : q27 = q3) (q356 : log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q34)
                                          (q357 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
                                          (q358 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q359 : log 1 = 0) (q360 : log (rexp
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                          (q361 : OAI.NumberTheory.HeckeWeil.Money.scale 1
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                          (q362 : q335 = -q346) (q363 : q346 = OAI.NumberTheory.HeckeWeil.Money.scale 210 q345) (q364 : q8 = -q345) (q365 : q6 = q344) (q366 : @LT.lt ℝ _ 0 1) =>
                                          have q397 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q394 q396 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q365) :);
                                          have q406 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q402 q405 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q364) :);
                                          have q407 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q397 q406 :); have q420 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q417 q419
                                          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q363) :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q362 :);
                                          have q434 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q425 q432 q433 :); have q435 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q420 q434 :);
                                          have q436 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q407 q435 :); have q448 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q445 q447
                                          (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q361) :); have q452 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q446 q451 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q360) :);
                                          have q453 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q448 q452 :); have q461 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q460 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q359) :);
                                          have q471 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q466 q470 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q355) :);
                                          have q488 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q484 q487 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q352) :);
                                          have q489 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q471 q488 :); have q490 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q461 q489 :);
                                          have q491 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q453 q490 :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q436 q491 :);
                                          have q504 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q498 q503 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q31 _ q350) :);
                                          have q515 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q510 q514 q357 :); have q516 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q504 q515 :);
                                          have q522 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q519 q521 q356 :); have q528 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q527
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q513 _ _ q12
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 _ _ q508 q12
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q389 q391 q512 q12 q376))) q354 :);
                                          have q529 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q522 q528 :); have q530 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q516 q529 :);
                                          have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535 q538 q353 :); have q543 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payZero 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 _) q542 q351 :);
                                          have q544 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q539 q543 :); have q581 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q575 q580 q348 :); have q600 := (fun (q367 : q18 < q336) =>
                                          have q557 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q548 q556 q367 :); have q592 := (q343 q365 q364 q363 q362 q355 q352 q358 q354 q353 q351 q367 :);
                                          have q593 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q591 q366 q592 :); have q594 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q584 q589 q593 :);
                                          have q595 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q581 q594 :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q557 q595 :);
                                          have q597 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q544 q596 :); have q598 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q530 q597 :);
                                          have q599 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q492 q598 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q599 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q600 :)
                                        let q615 := OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q6
                                        let q616 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q18
                                        let q617 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q8 + q616
                                        let q618 := q615 + q617
                                        let q619 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q346
                                        let q620 := OAI.NumberTheory.HeckeWeil.Money.scale 372204000 q27
                                        let q621 := q619 + (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q335 + q620)
                                        let q622 := q618 + q621
                                        let q623 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q345
                                        have q624 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q12
                                        let q625 := OAI.NumberTheory.HeckeWeil.Money.scale 372204000 q3
                                        let q626 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q625
                                        have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q626 _ q624
                                        have q628 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q623 _ q627
                                        have q629 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q622 _ q628
                                        let q630 := q40 + q626
                                        let q631 := q623 + q630
                                        let q632 := OAI.NumberTheory.HeckeWeil.Money.scale 372204000 q12
                                        let q633 := q632 + q626
                                        have q634 := OAI.NumberTheory.HeckeWeil.Money.payScale 3722040 100 (q631 + q622) (q623 + q633 + q622) q12 q629
                                        have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q618 _ q621 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q615 _ q617 q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3722040 3722040 q6)))
                                        let q637 := OAI.NumberTheory.HeckeWeil.Money.scale 7444080 q6
                                        have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q637 + q617 + q621) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q623 _ q630 q345
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ _ q345 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3722040 17724 q345)))
                                        have q639 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q638
                                        have q640 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q621 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q617 _ q637 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q616 q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q8)))
                                        let q641 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3739764 q345 + q630
                                        have q642 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q641 _ q640
                                        let q644 := q637 + (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q8 + q616)
                                        let q645 := q644 + q621
                                        have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 3722040 q345
                                        have q647 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q646
                                        have q648 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q630 _ q647
                                        have q649 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q645 _ q648
                                        let q650 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q345
                                        let q651 := q650 + q630
                                        have q652 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 210 (q651 + q645) (q641 + q645) q345 q649
                                        have q653 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q651 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q621 _ q644 q346 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q619 _ _ q346
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q346)))
                                        have q657 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q346) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q427 _ q620 q335
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q335))
                                        have q658 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q644 _ q657
                                        have q659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q651 _ q658
                                        have q660 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q346
                                        have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q427 + q620) _ q660
                                        have q662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q644 _ q661
                                        have q663 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q651 _ q662
                                        have q664 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q663
                                        have q667 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q650 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ q626 q40 q3
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q104 q625 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q3)))
                                        let q668 := q619 + (q427 + q620)
                                        have q669 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q644 + q668) _ q667
                                        have q670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q644 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ _ q619 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q620 _ q427 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 372204000 372204000 q27)))
                                        let q671 := q40 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q104)
                                        let q672 := q650 + q671
                                        have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ q670
                                        let q675 := q619 + (q427 + OAI.NumberTheory.HeckeWeil.Money.scale 744408000 q27)
                                        have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q675 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ q637 q617 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7426356 17724 q6))
                                        have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ q676
                                        have q678 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q675 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q617 _ q637 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q616 q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q8)))
                                        have q679 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ q678
                                        have q680 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q677 q679
                                        have q681 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q18
                                        have q682 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q8) _ q681
                                        have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7426356 q6) _ q682
                                        have q684 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q675 _ q683
                                        have q685 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ q684
                                        let q690 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q18
                                        let q691 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q8 + q690
                                        let q692 := OAI.NumberTheory.HeckeWeil.Money.scale 7426356 q6 + q691
                                        let q693 := q692 + q675
                                        have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q693 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q650 q671 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
                                        let q695 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q345
                                        let q696 := q695 + q671 + q693
                                        have q697 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q696 (q672 + q693) 1 q694
                                        have q698 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q699 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q698
                                        have q700 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q699
                                        have q701 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q695 _ q700
                                        have q702 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q693 _ q701
                                        let q703 := OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q104
                                        let q704 := q695 + (q40 + q703)
                                        have q705 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q696 (q704 + q693) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q702
                                        have q707 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q692 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ _ q619 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q620 _ q427 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 372204000 372204000 q27)))
                                        have q708 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q704 _ q707
                                        have q710 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q695 + (q632 + q703)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3704316 _ q692 q668 q6
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3704316 q615 _ q691 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3722040 3704316 q6)))
                                        let q711 := q615 + q691 + q668
                                        have q712 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 3704316 q345
                                        have q713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q712
                                        have q714 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q632 + q703) _ q713
                                        have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q711 _ q714
                                        let q719 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q345
                                        have q720 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q719 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q703 _ q632 q3
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q104 q625 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q3)))
                                        have q721 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q711 _ q720
                                        have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q625 _ q723
                                        have q725 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q632 _ q724
                                        have q726 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q719 _ q725
                                        let q727 := q618 + q668
                                        have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q727 _ q726
                                        let q729 := q719 + (q632 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q625))
                                        let q730 := q719 + (q632 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q625))
                                        have q731 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q729 + q727) (q730 + q727) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q728
                                        have q732 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q618 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q619 q335 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q427 _ q620 q335
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q335)))
                                        have q733 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q730 _ q732
                                        have q734 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q731 q733
                                        have q736 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q719 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q626 _ q632 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q625 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
                                        have q737 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q622 _ q736
                                        have q738 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q719 + q633 + q622) (q730 + q622) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q737
                                        have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
                                        have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q345) _ q739
                                        have q741 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q633 _ q740
                                        have q742 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q622 _ q741
                                        have q750 := fun (q603 : q6 = q344) (q604 : q8 = -q345) (q605 : q346 = OAI.NumberTheory.HeckeWeil.Money.scale 210 q345) (q606 : q335 = -q346) (q607 : q27 = q3) (q608 : q18 = q347)
                                          (q609 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q610 : q27 ≤ q12) (q611 : q6 ≤ q345)
                                          (q612 : 0 < q3) (q613 : q18 < q336) => have q636 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q634 q635 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q603) :);
                                          have q643 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q639 q642 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q604) :);
                                          have q654 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q652 q653 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q605) :);
                                          have q655 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q643 q654 :); have q656 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q636 q655 :);
                                          have q665 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q606 :); have q666 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q659 q664 q665 :);
                                          have q674 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q669 q673 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q607) :);
                                          have q686 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q680 q685 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q608) :);
                                          have q687 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q674 q686 :); have q688 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q666 q687 :);
                                          have q689 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q656 q688 :); have q706 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q697 q705 q609 :);
                                          have q709 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q708 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 q704 _ _ q12
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ _ q695 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 q40 q632 q703 q12 q624))) q610 :);
                                          have q716 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q710 q715 q611 :); have q717 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q709 q716 :);
                                          have q718 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q706 q717 :); have q722 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payZero 372204000 _) q721 q612 :); have q735 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q711 _ q18
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q618 _ q668 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q617 q691 q615 q18 q682))) q734 q613 :); have q748 := (fun
                                          (q614 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q743 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q738 q742 q614 :);
                                          have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q735 q743 :); have q745 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q722 q744 :);
                                          have q746 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q718 q745 :); have q747 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q689 q746 :);
                                          (OAI.NumberTheory.HeckeWeil.Money.crash _ q747 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q748 :)
                                        have q751 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q750
                                        have q752 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q133 q139
                                        have q753 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                        have q754 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 210
                                        have q755 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q602 q751 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q3 q31
                                          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) 128 q208) q209 q208 q143 q752 q244 q109 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q2
                                          (@exp_pos _) q206) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q753 (log_inv (ParamV.P u ^ 210 :)) q754 (log_inv
                                          (ParamV.P u)) q47 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                                        have q756 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q342 q755 q142
                                        let q761 := q30 + q234
                                        have q762 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q761 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q258 q267 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q10 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q257 _ q454)))
                                        let q763 := q257 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q10
                                        have q764 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1179418683747972714364056389358508620906496
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q765 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q764
                                        have q766 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q765
                                        have q767 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q763 _ q766
                                        have q768 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q761 _ q767
                                        let q769 := q248 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q763
                                        have q770 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q267 + q763 + q761) (q769 + q761) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q768
                                        have q771 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q769 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q234 _ q30 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q216 _ q36 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q215 _ q169)))
                                        have q772 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q770 q771
                                        let q783 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q21
                                        let q784 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q25
                                        let q785 := OAI.NumberTheory.HeckeWeil.Money.scale 708960 q27
                                        let q786 := q784 + q785
                                        let q787 := q617 + (q783 + q786)
                                        let q788 := OAI.NumberTheory.HeckeWeil.Money.scale 708960 q3
                                        let q789 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q6
                                        let q790 := q788 + q789
                                        let q791 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q790
                                        have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1772400 q12
                                        have q793 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q792
                                        have q794 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q791 _ q793
                                        have q795 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q787 _ q794
                                        let q796 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q40
                                        have q797 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 100 (q796 + q791 + q787)
                                          (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1772400 q12 + q791 + q787) q12 q795
                                        have q798 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q789 _ q788 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q6))
                                        have q799 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q796 _ q798
                                        have q800 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q787 _ q799
                                        let q802 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q6
                                        let q803 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q788 + q802)
                                        let q804 := q796 + q803
                                        have q805 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q617 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q58 q783 q786 q21
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q21)))
                                        let q806 := q617 + (q58 + q786)
                                        have q807 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q806 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1063440 q796 _ q803 q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1063440 q40 _ _ q12
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1063440 q12)))
                                        let q808 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1063440 q12
                                        have q809 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 60 (q804 + q806) (q808 + q803 + q806) q12 q807
                                        have q813 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 708960 q3
                                        have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q802 _ q813
                                        have q815 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q814
                                        have q816 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q808 _ q815
                                        have q817 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q806 _ q816
                                        have q818 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q617 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960 q786 _ q58 q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960 q785 _ q784 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 708960 708960 q27)))
                                        let q819 := q808 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q104 + q802))
                                        have q820 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q819 _ q818
                                        have q822 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q6
                                        have q823 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q822
                                        have q824 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q823
                                        have q825 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q808 _ q824
                                        let q826 := OAI.NumberTheory.HeckeWeil.Money.scale 1417920 q27
                                        have q827 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q113 + q616 + (q58 + (q784 + q826))) _ q825
                                        have q828 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q8
                                        have q829 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q616 _ q828
                                        have q830 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q58 + (q784 + q826)) _ q829
                                        have q831 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q819 _ q830
                                        have q832 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q827 q831
                                        have q834 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q113 + q690) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q58 q25
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q150 q784 q826 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q25)))
                                        let q835 := q104 + q789
                                        let q836 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q835
                                        let q837 := q808 + q836
                                        have q838 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q837 _ q834
                                        have q839 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q21
                                        have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q150 + q826) _ q839
                                        have q841 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ q840
                                        have q842 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q837 _ q841
                                        have q843 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q837 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ q691 _ q8
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q113 _ q690 q8 q828))) q842
                                        let q848 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1063440 q12
                                        let q849 := q691 + (q783 + (q150 + q826))
                                        let q850 := q848 + q836 + q849
                                        have q851 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q850 (q837 + q849) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q837 _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q808 q836 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ q739)))
                                        let q852 := q848 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q835)
                                        have q853 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q850 (q852 + q849) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q849 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q836 _ q848 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q835 _ q698)))
                                        have q855 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960 _ _ q783 q27
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960 q785 q826 q150 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 708960 708960 q27)))
                                        have q856 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q852 _ q855
                                        let q857 := q783 + (q150 + q785)
                                        let q858 := q691 + q857
                                        have q859 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1063440 708960 q12
                                        have q860 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q859
                                        have q861 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q835) _ q860
                                        have q862 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q858 _ q861
                                        have q865 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q789 _ q813
                                        have q866 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q865
                                        let q867 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1772400 q12
                                        have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q867 _ q866
                                        have q869 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q858 _ q868
                                        let q871 := q867 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q790)
                                        let q872 := q617 + q857
                                        let q873 := q867 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q790)
                                        have q874 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q871 + q872) (q873 + q872) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q867 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q790 _ q723)))
                                        have q875 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q617 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q786 q783 q25
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q150 q784 q785 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q25)))
                                        have q876 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q873 _ q875
                                        have q877 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q874 q876
                                        have q879 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q787 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q791 _ q867 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q790 _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
                                        have q880 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q867 + q791 + q787) (q873 + q787) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q879
                                        have q888 := fun (q773 : q6 = q344) (q774 : q21 = OAI.NumberTheory.HeckeWeil.Money.scale 60 q12) (q775 : q27 = q3) (q776 : q18 = q347) (q777 : q25 = q8 + q21)
                                          (q778 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q779 : q27 ≤ q12) (q780 : 0 < q3)
                                          (q781 : q18 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q25) => have q801 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q797 q800
                                          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q773) :); have q810 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q774 :);
                                          have q811 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q805 q809 q810 :); have q812 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q801 q811 :);
                                          have q821 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q817 q820 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q775) :);
                                          have q833 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q832 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ _ q18
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q616 q690 q113 q18 q681))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q776) :);
                                          have q844 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q838 q843 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q25 _ q777) :);
                                          have q845 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q833 q844 :); have q846 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q821 q845 :);
                                          have q847 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q812 q846 :); have q854 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q851 q853 q778 :);
                                          have q863 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q856 q862 q779 :); have q864 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q854 q863 :);
                                          have q870 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 708960 _) q869 q780 :); have q878 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q858 _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q617 q691 q857 q18 q682)) q877 q781 :); have q886 := (fun
                                          (q782 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q881 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q880
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q787 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q867 _ q791 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ q739))) q782 :);
                                          have q882 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q878 q881 :); have q883 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q870 q882 :);
                                          have q884 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q864 q883 :); have q885 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q847 q884 :);
                                          (OAI.NumberTheory.HeckeWeil.Money.crash _ q885 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q886 :)
                                        let q892 := q43 + q763
                                        have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q892 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q37 _ q30 q31
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q33 _ q36 q31
                                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q32 q215 _ q31 q180)))
                                        have q894 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                        have q895 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _ q894
                                        have q896 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q895
                                        have q897 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q763 _ q896
                                        let q898 := q30 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q215 + q36)
                                        have q899 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q897
                                        have q900 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q893 q899
                                        have q901 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 75482795759870253719299608918944551738015744
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q902 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q901
                                        have q903 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q902
                                        have q904 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q763 _ q903
                                        have q905 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q904
                                        let q906 := q769 + q898
                                        have q907 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q906 (q248 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q763 + q898) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q905
                                        have q908 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q907
                                        have q909 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q900 q908
                                        have q910 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q892 + q38) q906 q349 q909
                                        have q911 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q4 q10 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q257 _ _ q3
                                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788708667 1733 q3)))
                                        have q912 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q911
                                        have q913 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q910 q912 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q3 q31 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) 128 q208)
                                        have q918 := fun (q1 : (¬ParamV.f u + loss u ≤ ParamV.X u ^ 100 / ParamV.P u :)) => have q332 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q331 q1 :);
                                          have q333 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q332 :); have q757 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q313 q314 q333 q756 :);
                                          have q758 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q276 _ q284 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q24 q25
                                          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24) 1) q142 q757 :); have q759 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q260 q275 q758 :);
                                          have q760 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q252 q759 :); have q889 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q888 q47
                                          (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q5 60) q109 q143 q160 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q244 q208 q758 :); have q890 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                                          (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
                                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q591 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q889 :); have q891 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q762 q772 q890 :);
                                          have q914 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q891 q913 :); have q915 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q760 q914 :);
                                          have q916 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q247 q915 :); have q917 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q165 q916 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q917 :)
                                        exact Classical.byContradiction q918)) (by positivity)

/-- Fraction in the majority orbit hitting a fixed mark. -/
lemma fraction_inter {α : Type*} {A B T : Set α}
    (hT : T.Finite) (ha : A ⊆ T) (hb : B ⊆ T)
    {r s : ℝ} (hr : 0 ≤ r)
    (hac : (1 - s) * T.ncard ≤ A.ncard)
    (hbc : (r + s) * T.ncard ≤ B.ncard) :
    r * A.ncard ≤ (A ∩ B).ncard := by
  have eq := Set.ncard_union_add_ncard_inter A B (hT.subset ha) (hT.subset hb)
  have le := Set.ncard_le_ncard (Set.union_subset ha hb) hT
  have e : (A.ncard : ℝ) + B.ncard ≤ T.ncard + (A ∩ B).ncard := by
    exact_mod_cast show A.ncard + B.ncard ≤ T.ncard + (A ∩ B).ncard by omega
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Set.ncard_le_ncard ha hT)) hr) ?_
  linarith only [e, hac, hbc]

end SAV.Approx
