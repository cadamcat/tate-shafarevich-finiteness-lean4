-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Test

/-!
# Numerical parameters for the archimedean construction

Adapted from `ShaFiniteness.Arch.Params`.

Roughly `P`-scale errors are used for the ordinary formal test,
whereas `L`-scale errors are used for seed construction and the
Fekete torsion test. `fogV` bounds all final `L`-scale errors.
The color width `widthV` is split into `cellsV` equal intervals;
`rowsV` of these are allotted to margins in the tapering argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open ParamV

private lemma upDy_facts {x : ℝ} (h : 1 ≤ x) :
    x ≤ upDy x ∧ (upDy x : ℝ) ≤ 2 * x := by
  simpa [upDy, max_eq_right h] using (upDySpec x).2.2

variable (u : ParamV)

def fogV := 1 / u.L ^ (1/10 : ℝ)

def widthV (s : ℝ) := s * u.L^2000

/-- Per-step slack in formal comparator displacement. -/
def blurV := 1 / u.P ^ (44 * A)

/-- Also used as (coarse) number of probe blocks. -/
def rowsV : ℕ := upDy (u.P ^ (45 * A))

lemma rows_boundsV :
    u.P ^ (45 * A) ≤ rowsV u ∧ (rowsV u : ℝ) ≤ 2 * u.P ^ (45 * A) := by
  exact upDy_facts (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := Real.log (P u)
                        let q3 := HeckeWeil.Money.scale 0 q2
                        let q4 : ℝ := Nat.cast (Param.r u.base)
                        let q5 := Real.log q4
                        let q6 : ℝ := Nat.cast u.base.t
                        let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6
                        let q8 := HeckeWeil.Money.scale 9000000 q7
                        let q9 := HeckeWeil.Money.scale 9000000 q5 + q8
                        let q10 := q3 + q9
                        let q11 := Real.log (P u ^ 90000)
                        let q12 := Real.log (q4 ^ 100)
                        let q13 := HeckeWeil.Money.scale 9000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))
                        let q14 := HeckeWeil.Money.scale 90000 q12 + q13
                        let q15 := HeckeWeil.Money.scale 1 (Real.log 1) + HeckeWeil.Money.scale 1 q11 + q14
                        have q16 := HeckeWeil.Money.payScale 1 90000 (q10 + q15) (HeckeWeil.Money.scale 90000 q2 + q9 + q15) q2 (@HeckeWeil.Money.payLeft 90000 _ _ _ _ (@HeckeWeil.Money.payLeft 90000 _ _ _ _
                          (@HeckeWeil.Money.payLeaf 0 90000 _)))
                        have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1 1 q11)
                        have q18 := HeckeWeil.Money.payRight _ _ _ q10 _ (HeckeWeil.Money.payLeft _ _ _ q14 _ q17)
                        have q19 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (P u) 90000)
                        let q20 := HeckeWeil.Money.scale 2 q11
                        let q21 := HeckeWeil.Money.scale 1 (Real.log 1) + q20
                        let q22 := q21 + q14
                        have q23 := HeckeWeil.Money.payLeft _ _ _ q22 _ (@HeckeWeil.Money.payRight 9000000 _ q9 q3 q5 (@HeckeWeil.Money.payLeft 9000000 _ _ q8 q5 (@HeckeWeil.Money.payLeaf 0 9000000 q5)))
                        let q24 := HeckeWeil.Money.scale 0 q5
                        let q25 := q3 + (q24 + q8)
                        have q26 := HeckeWeil.Money.payScale 90000 100 (q25 + q22) (q10 + q22) q5 q23
                        have q27 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payLeaf 90000 90000 q12)
                        have q28 := HeckeWeil.Money.payRight _ _ _ q25 _ (HeckeWeil.Money.payRight _ _ _ q21 _ q27)
                        have q29 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
                        have q30 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q16 q18 q19) (HeckeWeil.Money.payLe _ _ _ _ _ _ q26 q28 q29)
                        have q31 := HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payLeaf 0 1 (Real.log 1))
                        let q32 := HeckeWeil.Money.scale 180000 q12
                        let q33 := q32 + q13
                        have q34 := HeckeWeil.Money.payRight _ _ _ q25 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q31)
                        have q35 := HeckeWeil.Money.payLe _ _ _ _ _ _ q34 (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                        let q36 := HeckeWeil.Money.scale 0 q7
                        have q37 := HeckeWeil.Money.payRight 9000000 q36 q8 q24 q7 (HeckeWeil.Money.payLeaf 0 9000000 q7)
                        let q38 := HeckeWeil.Money.scale 0 (Real.log 1) + q20
                        let q39 := q38 + q33
                        have q40 := HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payRight _ _ _ q3 _ q37)
                        have q41 := HeckeWeil.Money.payLeaf 9000000 9000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6) :)
                        have q42 := HeckeWeil.Money.payRight _ _ _ q38 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q41)
                        have q43 := HeckeWeil.Money.payRight _ _ _ (q3 + (q24 + q36)) _ q42
                        have q44 := HeckeWeil.Money.NormLemma.ticomm q6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q45 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                        have q46 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q44 q45)
                        have q47 := HeckeWeil.Money.stepLL _ _ _ q35 (HeckeWeil.Money.payLe _ _ _ _ _ _ q40 q43 q46)
                        have q48 := HeckeWeil.Money.payLeft _ _ _ q39 _ (@HeckeWeil.Money.payRight 9000000 _ _ q3 q5 (@HeckeWeil.Money.payLeft 9000000 q24 _ q36 q5 (@HeckeWeil.Money.payLeaf 0 9000000 q5)))
                        have q49 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                        have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6
                          (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q6)))
                        have q51 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q50
                        have q52 := HeckeWeil.Money.Translate.yes _ _ q51 (Param.r_eq u.base)
                        have q53 := HeckeWeil.Money.DB.logPosLe _ _ q49 (HeckeWeil.Money.flipEq _ _ q52)
                        have q54 := HeckeWeil.Money.stepTL _ _ _ q49 (HeckeWeil.Money.flipEq _ _ q52)
                        have q55 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                          (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q4 99))
                        have q56 := HeckeWeil.Money.Translate.r_le _ _ _ _ q55 (HeckeWeil.Money.NormLemma.rr (P u))
                        have q57 := HeckeWeil.Money.Translate.yes _ _ q56 (@And.left _ _ (@P_bounds u))
                        have q58 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q54) q57
                        let q59 := HeckeWeil.Money.scale 9000000 q5 + q36
                        have q60 := HeckeWeil.Money.payRight 90000 (q38 + q14) q39 (q3 + q59) q12 (HeckeWeil.Money.payRight _ _ _ q38 _ q27)
                        have q61 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payLeaf 0 90000 q2)
                        have q62 := HeckeWeil.Money.payLe _ _ _ _ _ _ q60 (HeckeWeil.Money.payLeft _ _ _ (q38 + q14) _ q61) q58
                        have q63 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q48 q53) q62
                        have q64 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q54) q57
                        have q65 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                        have q66 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
                        have q67 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q65 q66)
                        have q68 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q67
                        have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ q68 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
                        have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q69
                        have q71 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q70
                        have q74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1 1 q11)
                        let q75 := HeckeWeil.Money.scale 90000 q2 + q59
                        have q76 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q14 _ q74)
                        have q77 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q11) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log 1))
                        have q78 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q14 _ q77)
                        have q87 := fun (q79 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q80 : HeckeWeil.Money.scale 10000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q82 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                          (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q79 :);
                          have q83 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                          (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q80 :); have q86 := (fun (q81 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                          have q84 := (HeckeWeil.Money.stepTL _ _ _ q83 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                          (@HeckeWeil.Money.payZero 10000 _) q81) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q82 q84) :) :); (HeckeWeil.Money.refuteLe _ _ q86 :)
                        have q88 := HeckeWeil.Money.protectCut _ q87 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                        have q89 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        have q90 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                          (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                        have q91 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q90
                        have q92 := HeckeWeil.Money.NormLemma.tr _ _ _ q91 (@HeckeWeil.Money.NormLemma.ti1' _)
                        have q93 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q92
                        have q94 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q93) (HeckeWeil.Money.NormLemma.rr q6)
                        have q95 := HeckeWeil.Money.Translate.yes _ _ q94 (Param.t_big u.base)
                        have q96 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q95
                        have q97 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 9000000 _) (@HeckeWeil.Money.payLeft 9000000 q75 _ q15 q7 (@HeckeWeil.Money.payRight 9000000 q59 q9 _ q7
                          (@HeckeWeil.Money.payRight 9000000 q36 q8 _ q7 (HeckeWeil.Money.payLeaf 0 9000000 q7)))) (HeckeWeil.Money.DB.mulPP _ _ q88 q96)
                        have q100 := fun (q1 : (¬1 ≤ P u ^ (45 * A) :)) => have q72 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q71 q1) :); have q73 := (HeckeWeil.Money.DB.logPosLt _ _
                          (HeckeWeil.Money.DB.evenPos _ 90000 q64) q72 :); have q98 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q76 q78 q73) q97 :); have q99 := (HeckeWeil.Money.stepLT _ _ _
                          (HeckeWeil.Money.stepLL _ _ _ q30 q47) (HeckeWeil.Money.stepLT _ _ _ q63 q98) :); (HeckeWeil.Money.crash _ q99 :)
                        exact Classical.byContradiction q100))

lemma rows_dyadicV : ∃ k : ℕ, rowsV u = 2^k := (upDySpec _).2.1

instance : NeZero (rowsV u) := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                    have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                    have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                      (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                                    have q5 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q3 q4) (Param.r_eq u.base)
                                    have q6 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q5)
                                    have q7 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                      (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q3 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                    have q8 := HeckeWeil.Money.Translate.r_le _ _ _ _ q7 (HeckeWeil.Money.NormLemma.rr (P u))
                                    have q9 := HeckeWeil.Money.Translate.yes _ _ q8 (@And.left _ _ (@P_bounds u))
                                    have q10 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q6) q9
                                    have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                    have q12 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
                                    have q13 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
                                    have q14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q13
                                    have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ q14 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
                                    have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q15
                                    have q17 := HeckeWeil.Money.NormLemma.rr (Nat.cast (rowsV u))
                                    have q18 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q16 q17) (@And.left _ _ (@rows_boundsV u))
                                    have q19 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q10) q18
                                    have q20 := HeckeWeil.Money.Translate.n_eq _ _ _ _ q17 HeckeWeil.Money.Translate.nzero
                                    have q23 := fun (q1 : ¬rowsV u ≠ 0) => have q21 := (HeckeWeil.Money.Translate.yes _ _ q20 (HeckeWeil.Money.Translate.nnpos _ q1) :); (HeckeWeil.Money.badPair _ _ q19 (HeckeWeil.Money.weakenEq _ _ q21) :)
                                    exact Classical.byContradiction q23)⟩

def cellsV : ℕ := upDy (rowsV u * u.L ^ 70)

lemma cells_boundsV :
    rowsV u * u.L ^ 70 ≤ cellsV u ∧ (cellsV u : ℝ) ≤ 2 * (rowsV u * u.L ^ 70) := by
  exact upDy_facts (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : ℝ := Nat.cast (rowsV u)
                        let q4 : ℝ := Nat.cast (Param.r u.base)
                        let q5 := Real.log q4
                        let q7 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
                        have q12 := fun (q8 : q7 ≤ 0) => have q11 := (fun (q9 : 0 < q5) => have q10 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q9 :); (HeckeWeil.Money.absurdLt _ _ q10 q8 :) :);
                          (HeckeWeil.Money.refuteLt _ _ q11 :)
                        have q15 := fun (q3 : 0 < q5) => have q14 := (fun (q6 : q7 ≤ 0) => HeckeWeil.Money.badPair _ _ q3 (HeckeWeil.Money.protectCut _ q12 q6) :); (HeckeWeil.Money.refuteLe _ _ q14 :)
                        have q16 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q22 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                        have q26 := fun (q17 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q18 : HeckeWeil.Money.scale 10000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q20 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                          (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q17 :);
                          have q21 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                          (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q18 :); have q25 := (fun (q19 : HeckeWeil.Money.scale 4 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q23 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                          (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q22 q19 :); have q24 := (HeckeWeil.Money.stepTT _ _ _ q20 (HeckeWeil.Money.stepTT _ _ _ q21 q23) :); (HeckeWeil.Money.crash _ q24 :) :);
                          (HeckeWeil.Money.refuteLt _ _ q25 :)
                        have q27 := HeckeWeil.Money.protectCut _ q26 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                        have q28 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                          (HeckeWeil.Money.Bridge.dyadic _ _ _ q16 2) HeckeWeil.Money.DB.onePos q27
                        have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        have q30 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                          (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                        have q31 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q30
                        have q32 := HeckeWeil.Money.NormLemma.tr _ _ _ q31 (@HeckeWeil.Money.NormLemma.ti1' _)
                        have q33 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q32
                        let q34 : ℝ := Nat.cast u.base.t
                        have q35 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q33) (HeckeWeil.Money.NormLemma.rr q34)
                        have q36 := HeckeWeil.Money.Translate.yes _ _ q35 (Param.t_big u.base)
                        have q37 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q36
                        let q39 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q34)
                        let q40 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q34
                        have q43 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q39) _ (HeckeWeil.Money.payLeaf 0 1 q40)
                        have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q43
                        have q45 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q40) _ (HeckeWeil.Money.payLeaf 1 1 q39)
                        have q46 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q45
                        have q51 := fun (q38 : q39 = q40) (q41 : q39 ≤ q5) => have q47 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q46 (HeckeWeil.Money.flipEq _ _ q38) :); have q50 := (fun (q42 : q5 < q40) =>
                          have q48 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q39 q5 q46 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q41) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q40
                          (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q44 q42) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q47 q48) :) :); (HeckeWeil.Money.refuteLt _ _ q50 :)
                        have q52 := HeckeWeil.Money.NormLemma.ticomm q34 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q53 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                        have q54 := HeckeWeil.Money.DB.rpPos _ q34 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                        have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q34 q34
                          (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q34)))
                        have q56 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q55
                        have q57 := HeckeWeil.Money.Translate.yes _ _ q56 (Param.r_eq u.base)
                        have q58 := HeckeWeil.Money.DB.logPosLe _ _ q54 (HeckeWeil.Money.flipEq _ _ q57)
                        have q59 := HeckeWeil.Money.protectCut _ q51 (HeckeWeil.Money.DB.rpLog _ _ _ q52 q53) q58
                        have q60 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q28 q37) q59
                        let q62 := HeckeWeil.Money.scale 1 q7
                        let q63 := HeckeWeil.Money.scale 100 q5
                        let q67 := q7 ^ 70
                        let q68 := Real.log (q67 * q2)
                        let q70 := Real.log q67
                        let q71 := Real.log q2
                        let q73 := Real.log (P u ^ 90000)
                        let q75 := Real.log (q4 ^ 100)
                        let q76 := Real.log (P u)
                        let q80 := Real.log q34
                        let q92 := Real.log q7
                        let q95 := HeckeWeil.Money.scale 368640000000 q76 + HeckeWeil.Money.scale 286720000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        have q96 := HeckeWeil.Money.payLeft _ _ _ q95 _ (HeckeWeil.Money.payLeaf 0 368640000000 q7)
                        let q97 := HeckeWeil.Money.scale 36864000000000 q5
                        let q98 := HeckeWeil.Money.scale 19875430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 1 + q97
                        let q99 := Real.log q5
                        let q100 := HeckeWeil.Money.scale 286720000 q99
                        let q101 := HeckeWeil.Money.scale 286720000 q92 + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                        let q102 := q100 + q101
                        let q103 := HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009230323480000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 573440000 (Real.log 1) + q102
                        have q104 := HeckeWeil.Money.payLeft _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q96)
                        let q105 := HeckeWeil.Money.scale 4096000 q70
                        let q106 := HeckeWeil.Money.scale 4096000 q68
                        let q107 := q105 + q106
                        let q108 := HeckeWeil.Money.scale 4096000 q71
                        let q109 := q108 + (HeckeWeil.Money.scale 4096000 q73 + HeckeWeil.Money.scale 286720000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                        let q110 := Real.log q40
                        let q111 := HeckeWeil.Money.scale 286720000 q110
                        let q112 := HeckeWeil.Money.scale 286720000 q80 + HeckeWeil.Money.scale 368640000000 q75
                        let q113 := q111 + q112 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                        let q114 := q107 + q109 + q113
                        let q115 := HeckeWeil.Money.scale 0 q7
                        let q116 := q115 + q95
                        let q117 := q98 + q116
                        let q118 := q117 + q103 + q114
                        let q119 := q98 + (HeckeWeil.Money.scale 368640000000 q7 + q95)
                        let q120 := q119 + q103
                        have q121 := HeckeWeil.Money.payScale 368640000000 1 q118 (q120 + q114) q7 (HeckeWeil.Money.payLeft _ _ _ q114 _ q104)
                        have q122 := HeckeWeil.Money.payLeft _ _ _ q103 _ (@HeckeWeil.Money.payLeft 36864000000000 q98 _ q116 q5 (@HeckeWeil.Money.payRight 36864000000000 q97 _ _ q5
                          (@HeckeWeil.Money.payLeaf 36864000000000 36864000000000 q5)))
                        let q123 := HeckeWeil.Money.scale 19875430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 1 + HeckeWeil.Money.scale 73728000000000 q5
                        let q124 := q123 + q116
                        let q125 := q124 + q103 + q114
                        have q126 := HeckeWeil.Money.payScale 368640000000 100 q118 q125 q5 (HeckeWeil.Money.payLeft _ _ _ q114 _ q122)
                        have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009230323480000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 573440000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 286720000 _ q101 q100 q92 (@HeckeWeil.Money.payLeft 286720000 _ _ _ q92
                          (@HeckeWeil.Money.payLeaf 0 286720000 q92)))
                        have q129 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payRight _ _ _ q124 _ q128)
                        let q130 := HeckeWeil.Money.scale 0 q92
                        let q131 := q100 + (q130 + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                        let q132 := HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009230323480000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 573440000 (Real.log 1) + q131
                        let q133 := q124 + q132
                        have q134 := HeckeWeil.Money.payScale 4096000 70 (q133 + q114) q125 q92 q129
                        have q135 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payLeft 4096000 q107 _ q109 q70 (@HeckeWeil.Money.payLeft 4096000 q105 _ q106 q70 (@HeckeWeil.Money.payLeaf 4096000 4096000 q70)))
                        have q137 := HeckeWeil.Money.payRight _ _ _ q123 _ (@HeckeWeil.Money.payRight 368640000000 _ q95 q115 q76 (@HeckeWeil.Money.payLeft 368640000000 _ _ _ q76 (@HeckeWeil.Money.payLeaf 0 368640000000 q76)))
                        let q138 := HeckeWeil.Money.scale 8192000 q70 + q106
                        let q139 := q138 + q109 + q113
                        have q140 := HeckeWeil.Money.payLeft _ _ _ q139 _ (HeckeWeil.Money.payLeft _ _ _ q132 _ q137)
                        let q141 := q115 + (HeckeWeil.Money.scale 0 q76 + HeckeWeil.Money.scale 286720000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                        let q142 := q123 + q141 + q132
                        have q143 := HeckeWeil.Money.payScale 4096000 90000 (q142 + q139) (q133 + q139) q76 q140
                        have q144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 4096000 4096000 q73)
                        have q145 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q144)
                        have q146 := HeckeWeil.Money.payRight _ _ _ q142 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q145)
                        have q148 := HeckeWeil.Money.payLeaf 36864000000000 36864000000000 q5
                        have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19875430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 1) _ q148
                        have q150 := HeckeWeil.Money.payLeft _ _ _ q132 _ (HeckeWeil.Money.payLeft _ _ _ q141 _ q149)
                        let q151 := HeckeWeil.Money.scale 8192000 q73
                        let q152 := q151 + HeckeWeil.Money.scale 286720000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        let q153 := q138 + (q108 + q152)
                        let q154 := q153 + q113
                        let q155 := q98 + q141
                        let q156 := q155 + q132
                        have q157 := HeckeWeil.Money.payScale 368640000000 100 (q156 + q154) (q142 + q154) q5 (HeckeWeil.Money.payLeft _ _ _ q154 _ q150)
                        have q158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 368640000000 q112 _ q111 q75
                          (@HeckeWeil.Money.payRight 368640000000 _ _ _ q75 (@HeckeWeil.Money.payLeaf 368640000000 368640000000 q75)))
                        have q159 := HeckeWeil.Money.payRight _ _ _ q156 _ (HeckeWeil.Money.payRight _ _ _ q153 _ q158)
                        have q161 := HeckeWeil.Money.payLeft _ _ _ q132 _ (@HeckeWeil.Money.payLeft 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q98 q141 _
                          (@HeckeWeil.Money.payLeft 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q97 _
                          (@HeckeWeil.Money.payLeaf 19872563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                        let q162 := HeckeWeil.Money.scale 737280000000 q75
                        let q163 := q111 + (HeckeWeil.Money.scale 286720000 q80 + q162)
                        let q164 := q153 + (q163 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                        let q165 := HeckeWeil.Money.scale 19872563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 1 + q97
                        let q166 := q165 + q141
                        let q167 := q166 + q132
                        let q168 := q167 + q164
                        have q169 := HeckeWeil.Money.payScale 286720000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q168 (q156 + q164) 1 (HeckeWeil.Money.payLeft _ _ _ q164 _ q161)
                        have q170 := HeckeWeil.Money.payLeaf 286720000 286720000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        have q171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q76) _ q170
                        have q172 := HeckeWeil.Money.payRight _ _ _ q165 _ (HeckeWeil.Money.payRight _ _ _ q115 _ q171)
                        have q173 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payLeft _ _ _ q132 _ q172)
                        have q174 := HeckeWeil.Money.payScale 286720000 1 q168 (q165 + (q115 + (HeckeWeil.Money.scale 0 q76 + HeckeWeil.Money.scale 573440000
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q132 + q164)
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q173
                        have q178 := HeckeWeil.Money.payLeaf 286720000 286720000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                        have q179 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q178
                        have q180 := HeckeWeil.Money.payRight _ _ _ q153 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q179)
                        have q182 := HeckeWeil.Money.payLeaf 573440000 569344000 (Real.log 1)
                        have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009230323480000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q182
                        have q184 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q131 _ q183)
                        have q185 := HeckeWeil.Money.payLeft _ _ _ (q153 + (q163 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q184
                        have q187 := HeckeWeil.Money.payLeaf 0 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                        have q188 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q187
                        have q189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q188
                        have q190 := HeckeWeil.Money.payRight _ _ _ q153 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q189)
                        let q191 := q166 + (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009230323480000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1142784000 (Real.log 1) + q131)
                        let q192 := q153 + (q163 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                        have q193 := HeckeWeil.Money.payScale 286720000 1 (q191 + q192) (q191 + (q153 + (q163 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q191 _ q190)
                        have q194 := HeckeWeil.Money.payLeaf 0 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                        have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q194
                        have q196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q195
                        have q197 := HeckeWeil.Money.payRight _ _ _ q153 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q196)
                        have q198 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q193 (HeckeWeil.Money.payRight _ _ _ q191 _ q197)
                        have q199 := HeckeWeil.Money.payLeaf 286720000 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                        have q200 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q199)
                        have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009230323480000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1142784000 (Real.log 1)) _ q200
                        have q202 := HeckeWeil.Money.payLeft _ _ _ q192 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q201)
                        have q205 := HeckeWeil.Money.payLeaf 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 573440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 856064000 (Real.log 1)) _ q205
                        let q207 := q130 + HeckeWeil.Money.scale 573440000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                        let q208 := q100 + q207
                        have q209 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q206)
                        let q210 := q166 + (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 856064000 (Real.log 1) + q208)
                        have q211 := HeckeWeil.Money.payScale 286720000 2 (q210 + q192) (q166 + (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009230323480000
                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 856064000 (Real.log 1) + q208) + q192) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q192 _ q209)
                        have q212 := HeckeWeil.Money.payLeaf 856064000 286720000 (Real.log 1)
                        have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009230323480000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q212
                        have q214 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q213)
                        have q215 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q211 (HeckeWeil.Money.payLeft _ _ _ q192 _ q214)
                        have q216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q194
                        have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q216
                        have q218 := HeckeWeil.Money.payRight _ _ _ q153 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q217)
                        let q220 := HeckeWeil.Money.scale 0 q71
                        let q221 := q220 + q152
                        have q222 := HeckeWeil.Money.payLeft _ _ _ q221 _ (@HeckeWeil.Money.payLeft 4096000 q105 _ q106 q70 (@HeckeWeil.Money.payLeaf 4096000 4096000 q70))
                        let q223 := q163 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                        have q224 := HeckeWeil.Money.payRight _ _ _ q210 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q222)
                        have q225 := HeckeWeil.Money.payLeft _ _ _ q223 _ (@HeckeWeil.Money.payRight 4096000 q221 _ q138 q71 (@HeckeWeil.Money.payLeft 4096000 q220 q108 q152 q71 (@HeckeWeil.Money.payLeaf 0 4096000 q71)))
                        have q226 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q224 (HeckeWeil.Money.payRight _ _ _ q210 _ q225)
                        have q227 := HeckeWeil.Money.payLeft _ _ _ q221 _ (@HeckeWeil.Money.payRight 4096000 q106 _ q105 q68 (@HeckeWeil.Money.payLeaf 4096000 4096000 q68))
                        have q228 := HeckeWeil.Money.payRight _ _ _ q210 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q227)
                        let q230 := HeckeWeil.Money.scale 0 q99
                        have q231 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q199)
                        have q232 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 856064000 (Real.log 1)) _ q231
                        let q233 := q105 + HeckeWeil.Money.scale 8192000 q68
                        let q234 := q233 + q221
                        let q235 := q234 + q223
                        have q236 := HeckeWeil.Money.payLeft _ _ _ q235 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q232)
                        have q237 := HeckeWeil.Money.payLeft _ _ _ q207 _ (HeckeWeil.Money.payLeaf 0 286720000 q99)
                        have q238 := HeckeWeil.Money.payRight 286720000 (q230 + q207) q208 (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 856064000 (Real.log 1)) q99 q237
                        have q239 := HeckeWeil.Money.payLeft _ _ _ q235 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q238)
                        have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 286720000 q92)
                        have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 856064000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q230 _ q240)
                        have q242 := HeckeWeil.Money.payLeft _ _ _ q235 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q241)
                        have q246 := HeckeWeil.Money.payLeaf 0 286720000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        have q247 := HeckeWeil.Money.payRight _ _ _ q220 _ (HeckeWeil.Money.payRight _ _ _ q151 _ q246)
                        let q248 := HeckeWeil.Money.scale 0 q80 + q162
                        have q249 := HeckeWeil.Money.payLeft _ _ _ (q111 + q248 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q233 _ q247)
                        let q250 := q230 + q101
                        let q251 := HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 856064000 (Real.log 1) + q250
                        let q252 := q166 + q251
                        have q253 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 286720000 q248 _ q111 q80
                          (@HeckeWeil.Money.payLeft 286720000 _ _ q162 q80 (@HeckeWeil.Money.payLeaf 0 286720000 q80)))
                        have q254 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q234 _ q253)
                        have q255 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q252 _ q249) q254
                        have q256 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 286720000 q111 _ q248 q110
                          (@HeckeWeil.Money.payLeaf 286720000 286720000 q110))
                        let q257 := q233 + (q220 + (q151 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
                        have q258 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q257 _ q256)
                        have q261 := HeckeWeil.Money.payLeft _ _ _ q251 _ (@HeckeWeil.Money.payLeft 19872563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 _ q165 q141 _
                          (@HeckeWeil.Money.payLeft 19872563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 _ _ q97 _
                          (@HeckeWeil.Money.payLeaf 0 19872563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 _)))
                        let q262 := HeckeWeil.Money.scale 573440000 q110
                        let q263 := q262 + q248
                        let q264 := q257 + (q263 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                        let q265 := HeckeWeil.Money.scale 0 1 + q97 + q141
                        let q266 := q265 + q251 + q264
                        have q267 := HeckeWeil.Money.payScale 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000922975004 6931 q266 (q252 + q264) 1
                          (HeckeWeil.Money.payLeft _ _ _ q264 _ q261)
                        have q268 := HeckeWeil.Money.payLeaf 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000
                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q269 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 856064000 (Real.log 1)) _ q268
                        have q270 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q269)
                        let q271 := q265 + (HeckeWeil.Money.scale 57344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018459500080000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 856064000 (Real.log 1) + q250) + q264
                        have q272 := HeckeWeil.Money.payScale 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000922975004 10000 q266 q271 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          (HeckeWeil.Money.payLeft _ _ _ q264 _ q270)
                        have q274 := HeckeWeil.Money.payLeaf 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009231081510000 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009228418570000
                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 856064000 (Real.log 1)) _ q274
                        have q276 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q275)
                        let q277 := HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009231081510000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 856064000 (Real.log 1) + q250
                        let q278 := q265 + q277 + q264
                        have q279 := HeckeWeil.Money.payScale 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000922841857 10000 q278 q271 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          (HeckeWeil.Money.payLeft _ _ _ q264 _ q276)
                        have q280 := HeckeWeil.Money.payLeft _ _ _ q277 _ (@HeckeWeil.Money.payLeft 19875430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 _ q98 q141 _
                          (@HeckeWeil.Money.payLeft 19875430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 _ _ q97 _
                          (@HeckeWeil.Money.payLeaf 0 19875430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006397139752724 _)))
                        let q281 := q155 + q277 + q264
                        have q282 := HeckeWeil.Money.payScale 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000922841857 6932 q278 q281 1 (HeckeWeil.Money.payLeft _ _ _ q264 _ q280)
                        have q283 := HeckeWeil.Money.payLeaf 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 1331470000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q284 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 856064000 (Real.log 1)) _ q283
                        have q285 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q284)
                        let q286 := q155 + q251
                        let q287 := q286 + q264
                        have q288 := HeckeWeil.Money.payScale 70000 19021 q287 q281 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q264 _ q285)
                        have q289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q187
                        have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q289
                        have q291 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q263 _ q290)
                        have q292 := HeckeWeil.Money.payScale 70000 4096 q287 (q286 + (q257 + (q263 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q286 _ q291)
                        have q293 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 286720000 q248 _ q262 q80
                          (@HeckeWeil.Money.payLeft 286720000 _ _ q162 q80 (@HeckeWeil.Money.payLeaf 0 286720000 q80)))
                        have q294 := HeckeWeil.Money.payRight _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q257 _ q293)
                        have q298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 368640000000 q112 _ q262 q75
                          (@HeckeWeil.Money.payRight 368640000000 _ q162 _ q75 (@HeckeWeil.Money.payLeaf 368640000000 368640000000 q75)))
                        have q299 := HeckeWeil.Money.payRight _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q257 _ q298)
                        have q300 := HeckeWeil.Money.payRight _ _ _ q98 _ (@HeckeWeil.Money.payRight 368640000000 _ q95 q115 q76 (@HeckeWeil.Money.payLeft 368640000000 _ _ _ q76 (@HeckeWeil.Money.payLeaf 0 368640000000 q76)))
                        let q301 := q262 + q112 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                        have q302 := HeckeWeil.Money.payLeft _ _ _ (q257 + q301) _ (HeckeWeil.Money.payLeft _ _ _ q251 _ q300)
                        have q303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 4096000 4096000 q73)
                        have q304 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payRight _ _ _ q220 _ q303)
                        let q305 := q117 + q251
                        have q306 := HeckeWeil.Money.payRight _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q304)
                        let q307 := HeckeWeil.Money.scale 4096000 q73 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        have q308 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payLeaf 0 4096000 q71)
                        have q309 := HeckeWeil.Money.payLeft _ _ _ q301 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q308)
                        let q311 := q108 + q307
                        have q312 := HeckeWeil.Money.payLeft _ _ _ q311 _ (@HeckeWeil.Money.payRight 4096000 q106 _ q105 q68 (@HeckeWeil.Money.payLeaf 4096000 4096000 q68))
                        have q313 := HeckeWeil.Money.payRight _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q312)
                        have q314 := HeckeWeil.Money.payLeaf 856064000 4096000 (Real.log 1)
                        have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q314
                        have q316 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q315)
                        let q317 := q107 + q311
                        let q318 := q317 + q301
                        have q321 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeaf 286720000 286720000 q110)
                        have q322 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 286720000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q321
                        let q323 := HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 860160000 (Real.log 1) + q250
                        have q324 := HeckeWeil.Money.payRight _ _ _ (q119 + q323) _ (HeckeWeil.Money.payRight _ _ _ q317 _ q322)
                        let q325 := q317 + q113
                        have q326 := HeckeWeil.Money.payLeft _ _ _ q325 _ (@HeckeWeil.Money.payRight 286720000 q323 _ q119 q99 (@HeckeWeil.Money.payRight 286720000 q250 q102 _ q99 (@HeckeWeil.Money.payLeft 286720000 q230 q100 q101 q99
                          (HeckeWeil.Money.payLeaf 0 286720000 q99))))
                        have q328 := HeckeWeil.Money.payLeaf 573440000 286720000 (Real.log 1)
                        have q329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q328
                        have q330 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q329)
                        have q331 := HeckeWeil.Money.payLeft _ _ _ q325 _ (@HeckeWeil.Money.payRight 573440000 _ q103 q119 _ (@HeckeWeil.Money.payLeft 573440000 _ _ q102 _ (@HeckeWeil.Money.payLeft 573440000 _ _ _ _ q205)))
                        have q332 := HeckeWeil.Money.payScale 286720000 2 (q119 + (HeckeWeil.Money.scale 28672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009229750040000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 573440000 (Real.log 1) + q102) + q325) (q120 + q325) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q331
                        have q333 := HeckeWeil.Money.payRight _ _ _ q107 _ (@HeckeWeil.Money.payRight 286720000 q307 _ q108 _ (@HeckeWeil.Money.payRight 286720000 _ _ _ _ q246))
                        have q334 := HeckeWeil.Money.payRight _ _ _ q120 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q333)
                        have q340 := fun (q61 : q62 = q63 → q39 = q40 → 0 < q7 → q5 ≤ q39 → 0 < q40) (q64 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0))) (q65 : q40 ≤ q5) (q66 : q68 < Real.log 1) (q69 : q68 = q70 + q71) (q72 : q73 ≤ q71) (q74 : q75 ≤ q76) (q77 : q5 ≤ q39) (q78 : q39 = q40) (q79 : Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q80) (q81 : HeckeWeil.Money.scale 19021 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q82 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q83 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                          (HeckeWeil.Money.NormLemma.qp 3 0)) (q84 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q85 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q86 : Real.log 1 = 0) (q87 : Real.log (Real.exp
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                          (q88 : HeckeWeil.Money.scale 1
                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                          (q89 : q75 = q63) (q90 : q73 = HeckeWeil.Money.scale 90000 q76) (q91 : q70 = HeckeWeil.Money.scale 70 q92) (q93 : q62 = q63) => have q127 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q126
                          (HeckeWeil.Money.weakenEq _ _ q93) :); have q136 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q134 (HeckeWeil.Money.payRight _ _ _ q133 _ q135) (@HeckeWeil.Money.flipEq q70 _ q91) :);
                          have q147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q143 q146 (HeckeWeil.Money.flipEq _ _ q90) :); have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q157 q159 (HeckeWeil.Money.flipEq _ _ q89) :);
                          have q175 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q174 (@HeckeWeil.Money.flipEq _ _ q88) :); have q176 := (HeckeWeil.Money.stepLL _ _ _ q147 (HeckeWeil.Money.stepLL _ _ _ q160 q175) :);
                          have q177 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q127 q136) q176 :); have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q173 (HeckeWeil.Money.payRight _ _ _ q167 _ q180)
                          (@HeckeWeil.Money.flipEq _ _ q87) :); have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 569344000 _) q185 (HeckeWeil.Money.flipEq _ _ q86) :);
                          have q203 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q202 (@HeckeWeil.Money.flipEq _ _ q83) :); have q204 := (HeckeWeil.Money.stepLL _ _ _ q181 (HeckeWeil.Money.stepLL _ _ _ q186 q203) :);
                          have q219 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q215 (HeckeWeil.Money.payRight _ _ _ q210 _ q218) (@HeckeWeil.Money.flipEq _ _ q82) :); have q229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q226 q228
                          (@HeckeWeil.Money.flipEq q68 _ q69) :); have q295 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 286720000 _ _ q286 _ (@HeckeWeil.Money.payRight 286720000 _ _ q257 _
                          (@HeckeWeil.Money.payRight 286720000 _ _ q263 _ q179))) q294 q79 :); have q296 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q288 q292 q81) q295 :); have q297 := (HeckeWeil.Money.stepTL _ _ _
                          (HeckeWeil.Money.payLt _ _ _ _ _ _ q279 q282 q84) q296 :); have q310 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q306 (HeckeWeil.Money.payRight _ _ _ q305 _ q309) q72 :);
                          have q319 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q313 (HeckeWeil.Money.payLeft _ _ _ q318 _ q316) q66 :); have q320 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q299 q302 q74)
                          (HeckeWeil.Money.stepLT _ _ _ q310 q319) :); have q335 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q325 _ q330) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q332 q334) q64 :); have q339 := (fun
                          (q94 : 0 < q7) => have q243 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q236 q239) q242 (@HeckeWeil.Money.flipEq q92 _ (@HeckeWeil.Money.DB.mulLogP _ q5 q94)) :);
                          have q244 := (HeckeWeil.Money.stepLL _ _ _ q219 (HeckeWeil.Money.stepLL _ _ _ q229 q243) :); have q245 := (HeckeWeil.Money.stepLL _ _ _ q177 (HeckeWeil.Money.stepLL _ _ _ q204 q244) :);
                          have q259 := (HeckeWeil.Money.DB.mulLogP _ _ (q61 q93 q78 q94 q77) :); have q260 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q255 q258 (HeckeWeil.Money.flipEq _ _ q259) :); have q273 := (HeckeWeil.Money.stepLT _ _ _ q260
                          (HeckeWeil.Money.payLt _ _ _ _ _ _ q267 q272 q85) :); have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q326 (@HeckeWeil.Money.Bridge.cmpLe _ q40 q110 (@HeckeWeil.Money.Bridge.right q40) _ q5 q99
                          (HeckeWeil.Money.Bridge.right q5) (q61 q93 q78 q94 q77) q65) :); have q336 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 368639999999 _ _ _ _ q7 (@HeckeWeil.Money.payZero 368640000000 _)
                          (@HeckeWeil.Money.payLeft 368640000000 _ _ q318 q7 (@HeckeWeil.Money.payLeft 368640000000 q117 q119 _ q7 (HeckeWeil.Money.payRight _ _ _ q98 _ q96))) q94) (HeckeWeil.Money.stepLL _ _ _ q327 q335) :);
                          have q337 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q273 q297) (HeckeWeil.Money.stepTT _ _ _ q320 q336) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q245 q337) :) :);
                          (HeckeWeil.Money.refuteLt _ _ q339 :)
                        let q346 := HeckeWeil.Money.scale 100 q40
                        let q347 := q346 + HeckeWeil.Money.scale 100 q39
                        let q348 := q63 + q115 + q347
                        have q349 := HeckeWeil.Money.payScale 1 1 q348 (q63 + q62 + q347) q7 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payRight 1 q115 q62 q63 q7 (@HeckeWeil.Money.payLeaf 0 1 q7)))
                        let q350 := HeckeWeil.Money.scale 200 q5 + q115
                        have q351 := HeckeWeil.Money.payScale 1 100 q348 (q350 + q347) q5 (@HeckeWeil.Money.payLeft 100 _ _ q347 q5 (@HeckeWeil.Money.payLeft 100 q63 _ q115 q5 (@HeckeWeil.Money.payLeaf 100 100 q5)))
                        have q353 := HeckeWeil.Money.payRight _ _ _ q346 _ (HeckeWeil.Money.payLeaf 0 100 q39)
                        let q354 := HeckeWeil.Money.scale 0 q39
                        have q355 := HeckeWeil.Money.payLeft _ _ _ q354 _ (HeckeWeil.Money.payLeaf 100 100 q40)
                        let q357 := HeckeWeil.Money.scale 200 q40 + q354
                        have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5) _ (HeckeWeil.Money.payLeaf 0 1 q7)
                        have q364 := fun (q341 : q62 = q63) (q342 : q39 = q40) (q343 : 0 < q7) (q344 : q5 ≤ q39) => have q352 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q349 q351 (HeckeWeil.Money.weakenEq _ _ q341) :);
                          have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q350 _ q353) (HeckeWeil.Money.payRight _ _ _ q350 _ q355) (HeckeWeil.Money.weakenEq _ _ q342) :);
                          have q359 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q350 + q357)) (HeckeWeil.Money.payLeft _ _ _ q357 _ q358) q343 :); have q360 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                          (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q63 _ q62 q5 (@HeckeWeil.Money.payLeaf 100 100 q5))) (@HeckeWeil.Money.payRight 100 _ q347 _ q39 q353) q344 :); have q363 := (fun
                          (q345 : q40 ≤ 0) => have q361 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q40 _ (@HeckeWeil.Money.payRight 100 _ q357 _ q40 q355) (@HeckeWeil.Money.payZero 100 _) q345) q360 :);
                          have q362 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q352 q356) (HeckeWeil.Money.stepTL _ _ _ q359 q361) :); (HeckeWeil.Money.crash _ q362 :) :); (HeckeWeil.Money.refuteLe _ _ q363 :)
                        have q365 := HeckeWeil.Money.DB.evenPos _ 70 (HeckeWeil.Money.protectCut _ q15 q60)
                        have q366 := HeckeWeil.Money.stepTL _ _ _ q54 (HeckeWeil.Money.flipEq _ _ q57)
                        have q367 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                          (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q4 99))
                        have q368 := HeckeWeil.Money.Translate.r_le _ _ _ _ q367 (HeckeWeil.Money.NormLemma.rr (P u))
                        have q369 := HeckeWeil.Money.Translate.yes _ _ q368 (@And.left _ _ (@P_bounds u))
                        have q370 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q366) q369
                        have q371 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                        have q372 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
                        have q373 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q371 q372)
                        have q374 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q373
                        have q375 := HeckeWeil.Money.NormLemma.tr _ _ _ q374 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
                        have q376 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q375
                        have q377 := HeckeWeil.Money.Translate.r_le _ _ _ _ q376 (HeckeWeil.Money.NormLemma.rr q2)
                        have q378 := HeckeWeil.Money.Translate.yes _ _ q377 (@And.left _ _ (@rows_boundsV u))
                        have q379 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q370) q378
                        have q380 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q7 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                          (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _)) (HeckeWeil.Money.NormLemma.qp_nat 69)
                        have q381 := HeckeWeil.Money.NormLemma.tr _ _ _ q380 (HeckeWeil.Money.NormLemma.rpnat q7 69)
                        have q382 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 70) q381
                        have q383 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q382
                        have q384 := HeckeWeil.Money.NormLemma.tr _ _ _ q383 (HeckeWeil.Money.NormLemma.ticomm q2 q67)
                        have q385 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q384
                        have q388 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q365 q379)
                        have q389 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q370) q378
                        have q390 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q366) q369
                        have q391 := HeckeWeil.Money.DB.logPosLe _ _ q366 (HeckeWeil.Money.weakenEq _ _ q57)
                        have q392 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                        have q393 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                        have q396 := fun (q1 : (¬1 ≤ q2 * L u ^ 70 :)) => have q386 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q385 q1) :); have q387 := (HeckeWeil.Money.DB.logPosLt _ _
                          (HeckeWeil.Money.DB.mulPP _ _ q365 q379) q386 :); have q394 := (HeckeWeil.Money.protectCut _ q340 (HeckeWeil.Money.protectCut _ q364) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
                          (HeckeWeil.Money.Bridge.dyadic _ _ _ q16 2) HeckeWeil.Money.DB.onePos q27) q59 q387 q388 q389 q390 q391 (HeckeWeil.Money.DB.rpLog _ _ _ q52 q53) (@HeckeWeil.Money.DB.logPosLe _ q34 (@Real.exp_pos _) q36) q392
                          (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q393
                          (HeckeWeil.Money.DB.powLog q4 100) (HeckeWeil.Money.DB.powLog (P u) 90000) (HeckeWeil.Money.DB.powLog q7 70) (HeckeWeil.Money.DB.mulScale 99 0 q5) :);
                          (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q15 q60) q394 :)
                        exact Classical.byContradiction q396))

set_option maxHeartbeats 4000000 in
lemma rows_leV : rowsV u ≤ cellsV u := by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : ℝ := Nat.cast (Param.r u.base)
                                           let q3 := Real.log q2
                                           let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                           let q5 := Real.log q4
                                           have q6 := HeckeWeil.Money.payLeaf 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160009043779410 q5
                                           let q7 := Real.log q3
                                           let q8 := HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q7
                                           let q9 := q4 ^ 70
                                           let q10 := Real.log q9
                                           let q11 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q10
                                           let q12 : ℝ := Nat.cast (rowsV u)
                                           let q13 := q9 * q12
                                           let q14 := Real.log q13
                                           let q15 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q14
                                           let q16 := HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 99 0)) + (q11 + q15)
                                           have q17 := HeckeWeil.Money.payLeft _ _ _ q16 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q6)
                                           have q18 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 1600078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1))) _ q17
                                           let q19 := Real.log q12
                                           let q20 := Real.log (P u)
                                           let q21 := Real.log q20
                                           let q22 := HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q21
                                           let q23 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q19 + q22
                                           let q24 := Real.log (q4 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999)
                                           let q25 := HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q24
                                           let q26 := q23 + (q25 + HeckeWeil.Money.scale 160007890000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                           let q27 : ℝ := Nat.cast u.base.t
                                           let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q27
                                           let q29 := Real.log q28
                                           let q30 := HeckeWeil.Money.scale 160007890000000 q29
                                           let q31 := Real.log q27
                                           let q32 := q30 + HeckeWeil.Money.scale 160007890000000 q31
                                           let q33 := q32 + (HeckeWeil.Money.scale 160007890000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           let q34 := q26 + q33
                                           let q35 := q8 + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 q5
                                           let q36 := HeckeWeil.Money.scale 3584003584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153780563779410 q5
                                           let q37 := q8 + q36
                                           let q38 := q37 + q16
                                           let q39 := HeckeWeil.Money.scale 1600078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) + q38 + q34
                                           have q40 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 70
                                             (HeckeWeil.Money.scale 1600078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) + (q35 + q16) + q34) q39 q5 (HeckeWeil.Money.payLeft _ _ _ q34 _ q18)
                                           have q41 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q11 _ q15 q10
                                             (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q10))
                                           have q42 := HeckeWeil.Money.payRight _ _ _
                                             (HeckeWeil.Money.scale 1600078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q35 _ q41)
                                           have q43 := HeckeWeil.Money.payLe _ _ _ _ _ _ q40 (HeckeWeil.Money.payLeft _ _ _ q34 _ q42) (@HeckeWeil.Money.flipEq q10 _ (@HeckeWeil.Money.DB.powLog q4 70))
                                           have q44 := HeckeWeil.Money.payLeaf 0 1600078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                           have q45 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q44
                                           have q46 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log 1)) _ q45
                                           let q47 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q10 + q15
                                           let q48 := HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 99 0)) + q47
                                           let q49 := q35 + q48
                                           have q50 := HeckeWeil.Money.payLeft _ _ _ q34 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q46)
                                           let q51 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) + q49
                                           let q52 := q51 + q34
                                           have q53 := HeckeWeil.Money.payScale 160007890000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q52
                                             (HeckeWeil.Money.scale 1600078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) + q49 + q34) 1 q50
                                           have q54 := HeckeWeil.Money.payLeaf 160007890000000 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                           have q55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q54
                                           have q56 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log 1)) _ q55
                                           have q57 := HeckeWeil.Money.payLeft _ _ _ q34 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q56)
                                           have q58 := HeckeWeil.Money.payScale 160007890000000 1 q52 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 320015780000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) + q49 + q34) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q57
                                           have q59 := HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q58 (@HeckeWeil.Money.flipEq _ _
                                             (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                           have q60 := HeckeWeil.Money.payLeaf 160007890000000 160007890000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                           have q61 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q60
                                           have q62 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q61)
                                           have q63 := HeckeWeil.Money.payLe _ _ _ _ _ _ q57 (HeckeWeil.Money.payRight _ _ _ q51 _ q62) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                           have q64 := HeckeWeil.Money.payLeaf 160007890000000 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000833763630000000 (Real.log 1)
                                           have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q64
                                           have q66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q65
                                           let q67 := q26 + (q32 + (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                           have q68 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q66)
                                           have q69 := HeckeWeil.Money.payLe _ _ _ _ _ _ q68 (@HeckeWeil.Money.payZero 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000833763630000000 _)
                                             (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                           have q70 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q43 q59) (HeckeWeil.Money.stepLL _ _ _ q63 q69)
                                           have q71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 160007890000000 (Real.log 1))) _
                                             (@HeckeWeil.Money.payRight 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 _ q48 q35 _
                                             (@HeckeWeil.Money.payLeft 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 _ _ q47 _
                                             (@HeckeWeil.Money.payLeaf 0 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 _)))
                                           have q72 := HeckeWeil.Money.payLeaf 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                           have q73 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q72
                                           have q74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q73
                                           have q75 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q74)
                                           let q76 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q47
                                           let q77 := q35 + q76
                                           let q78 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 160007890000000 (Real.log 1)) + q77
                                           let q79 := q26 + (q32 + (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001987543040000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                           let q80 := q78 + q79
                                           have q81 := HeckeWeil.Money.payScale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 1 (q78 + q67) q80 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q78 _ q75)
                                           have q82 := HeckeWeil.Money.payLeaf 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                           have q83 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001987543040000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0))) _ q82
                                           have q84 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q83
                                           have q85 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q84)
                                           have q86 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q81 (HeckeWeil.Money.payRight _ _ _ q78 _ q85)
                                           have q87 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q71) q86 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                           have q88 := HeckeWeil.Money.payLeaf 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001987543040000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 160007890000000 (Real.log 1)) _ q88
                                           have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q89
                                           have q91 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q90)
                                           have q92 := HeckeWeil.Money.payScale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 2 q80
                                             (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 160007890000000 (Real.log 1)) + q77 + q79) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q91
                                           have q93 := HeckeWeil.Money.payLeaf 160007890000000 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log 1)
                                           have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q93
                                           have q95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q94
                                           have q96 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q95)
                                           have q97 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q78 _ q85) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 q96) (@HeckeWeil.Money.weakenEq _ _
                                             (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                           have q98 := HeckeWeil.Money.payLeaf 0 160007890000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           have q99 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q98)
                                           let q100 := HeckeWeil.Money.scale 0 q31
                                           have q101 := HeckeWeil.Money.payLeft _ _ _ (q30 + q100 + (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001987543040000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q99
                                           let q102 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + q77
                                           have q103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001987543040000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 160007890000000 q100 _ q30 q31 (@HeckeWeil.Money.payLeaf 0 160007890000000 q31))
                                           have q104 := HeckeWeil.Money.payRight _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q26 _ q103)
                                           have q105 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q102 _ q101) q104
                                           have q106 := HeckeWeil.Money.payLeaf 160007890000000 160007890000000 q29
                                           have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001987543040000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q100 _ q106)
                                           let q108 := q25 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q109 := q23 + q108
                                           have q110 := HeckeWeil.Money.payRight _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q107)
                                           have q119 := fun (q111 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q112 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q114 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                             (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q111 :); have q115 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                             (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q112 :);
                                             have q118 := (fun (q113 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q116 := (HeckeWeil.Money.stepTL _ _ _ q115 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                             (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q113) :); (HeckeWeil.Money.crash _
                                             (HeckeWeil.Money.stepTT _ _ _ q114 q116) :) :); (HeckeWeil.Money.refuteLe _ _ q118 :)
                                           have q120 := HeckeWeil.Money.protectCut _ q119 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                           have q121 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                           have q122 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                             (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                           have q123 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q122
                                           have q124 := HeckeWeil.Money.NormLemma.tr _ _ _ q123 (@HeckeWeil.Money.NormLemma.ti1' _)
                                           have q125 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q124
                                           have q126 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q125) (HeckeWeil.Money.NormLemma.rr q27)
                                           have q127 := HeckeWeil.Money.Translate.yes _ _ q126 (Param.t_big u.base)
                                           have q128 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q127
                                           have q129 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q120 q128)
                                           have q130 := HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q110 (HeckeWeil.Money.flipEq _ _ q129)
                                           have q131 := HeckeWeil.Money.payLeft _ _ _ q76 _
                                             (@HeckeWeil.Money.payRight 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 _ _ q8 q5
                                             (@HeckeWeil.Money.payLeaf 0 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 q5))
                                           have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1))) _ q131
                                           let q133 := HeckeWeil.Money.scale 320015780000000 q29
                                           let q134 := q133 + q100
                                           let q135 := q134 + (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001987543040000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           let q136 := q109 + q135
                                           have q137 := HeckeWeil.Money.payLeaf 0 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 99 0))
                                           let q138 := HeckeWeil.Money.scale 0 q5
                                           have q139 := HeckeWeil.Money.payRight _ _ _ (q8 + q138) _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q137)
                                           have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1))) _ q139
                                           have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1))) _ (@HeckeWeil.Money.payLeft 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 _ _ q48 q7
                                             (@HeckeWeil.Money.payLeft 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 q8 _ q138 q7
                                             (@HeckeWeil.Money.payLeaf 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 q7)))
                                           have q142 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q140) (HeckeWeil.Money.payLeft _ _ _ q136 _ q141)
                                           let q144 := HeckeWeil.Money.scale 1 q4
                                           let q145 := HeckeWeil.Money.scale 100 q3
                                           let q147 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q27)
                                           let q151 := HeckeWeil.Money.scale 0 q3
                                           let q152 := HeckeWeil.Money.scale 100 q147
                                           let q153 := HeckeWeil.Money.scale 100 q28 + q152
                                           let q154 := q151 + q144 + q153
                                           have q155 := HeckeWeil.Money.payScale 1 100 q154 (q145 + q144 + q153) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 _ q145 q144 q3 (@HeckeWeil.Money.payLeaf 0 100 q3)))
                                           let q156 := q151 + HeckeWeil.Money.scale 2 q4
                                           have q157 := HeckeWeil.Money.payScale 1 1 q154 (q156 + q153) q4 (@HeckeWeil.Money.payLeft 1 _ _ q153 q4 (@HeckeWeil.Money.payRight 1 q144 _ q151 q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                                           have q159 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeaf 0 100 q28)
                                           let q160 := HeckeWeil.Money.scale 0 q28
                                           have q161 := HeckeWeil.Money.payRight _ _ _ q160 _ (HeckeWeil.Money.payLeaf 100 100 q147)
                                           have q168 := fun (q143 : q144 = q145) (q146 : q147 = q28) (q148 : q147 ≤ q3) (q149 : 0 < q28) => have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q155 q157 (HeckeWeil.Money.flipEq _ _ q143) :);
                                             have q162 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q156 _ q159) (HeckeWeil.Money.payRight _ _ _ q156 _ q161) (HeckeWeil.Money.flipEq _ _ q146) :);
                                             have q163 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q156 _ q161) (@HeckeWeil.Money.payLeft 100 q156 _ _ q3 (@HeckeWeil.Money.payLeft 100 q151 q145 _ q3
                                             (@HeckeWeil.Money.payLeaf 0 100 q3))) q148 :); have q167 := (fun (q150 : q4 ≤ 0) => have q164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q153 q4
                                             (@HeckeWeil.Money.payRight 1 q144 _ q145 q4 (@HeckeWeil.Money.payLeaf 1 1 q4))) (@HeckeWeil.Money.payZero 1 _) q150 :); have q165 := (HeckeWeil.Money.stepTL _ _ _
                                             (@HeckeWeil.Money.payLt 99 _ _ _ _ q28 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q153 _ q28 q159) q149) q164 :); have q166 := (HeckeWeil.Money.stepLT _ _ _
                                             (HeckeWeil.Money.stepLL _ _ _ q158 q162) (HeckeWeil.Money.stepLT _ _ _ q163 q165) :); (HeckeWeil.Money.crash _ q166 :) :); (HeckeWeil.Money.refuteLe _ _ q167 :)
                                           have q169 := HeckeWeil.Money.NormLemma.ticomm q27 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q170 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                           have q171 := HeckeWeil.Money.DB.rpPos _ q27 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                           have q172 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                             (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q27 q27 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q27)))
                                           have q173 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q172
                                           have q174 := HeckeWeil.Money.Translate.yes _ _ q173 (Param.r_eq u.base)
                                           have q175 := HeckeWeil.Money.DB.logPosLe _ _ q171 (HeckeWeil.Money.flipEq _ _ q174)
                                           have q176 := HeckeWeil.Money.protectCut _ q168 (HeckeWeil.Money.DB.mulScale 99 0 q3) (HeckeWeil.Money.DB.rpLog _ _ _ q169 q170) q175 (HeckeWeil.Money.DB.mulPP _ _ q120 q128)
                                           have q177 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q176)
                                           have q178 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q132) q142 q177
                                           have q179 := HeckeWeil.Money.payLeft _ _ _ q135 _
                                             (@HeckeWeil.Money.payRight 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 _ q108 q23 q24
                                             (@HeckeWeil.Money.payLeft 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 _ q25 _ q24
                                             (@HeckeWeil.Money.payLeaf 0 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q24)))
                                           let q180 := HeckeWeil.Money.scale 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002147550930000000 q7
                                           let q181 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + (q180 + q138 + q48)
                                           let q182 := HeckeWeil.Money.scale 0 q24
                                           let q183 := q182 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q184 := q23 + q183 + q135
                                           let q185 := q181 + q184
                                           have q186 := HeckeWeil.Money.payScale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410 1000000 q185 (q181 + q136) q24
                                             (HeckeWeil.Money.payRight _ _ _ q181 _ q179)
                                           have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1))) _ (@HeckeWeil.Money.payLeft 3584003584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153780563779410 _ _ q48 q5
                                             (@HeckeWeil.Money.payRight 3584003584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153780563779410 q138 q36 q180 q5
                                             (@HeckeWeil.Money.payLeaf 0 3584003584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153780563779410 q5)))
                                           let q188 := q180 + q36
                                           let q189 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + (q188 + q48)
                                           have q190 := HeckeWeil.Money.payScale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410 1000001 q185 (q189 + q184) q5
                                             (HeckeWeil.Money.payLeft _ _ _ q184 _ q187)
                                           have q191 := HeckeWeil.Money.payLe _ _ _ _ _ _ q186 q190 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q4 1000000 999999 (@HeckeWeil.Money.relax _ q4 q176)))
                                           have q192 := HeckeWeil.Money.stepLL _ _ _ q130 (HeckeWeil.Money.stepLL _ _ _ q178 q191)
                                           have q193 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q87 q97) q192
                                           have q194 := HeckeWeil.Money.payLeft _ _ _ q135 _
                                             (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q23 q183 q19
                                             (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ q22 q19
                                             (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q19)))
                                           have q195 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q189 _ q10
                                             (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ _ q10
                                             (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q16 q48 q188 q10 q41)))
                                             (HeckeWeil.Money.payRight _ _ _ q189 _ q194)
                                           have q196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q15 _ q11 q14
                                             (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q14))
                                           have q197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q188 _ q196)
                                           let q198 := HeckeWeil.Money.scale 0 q19
                                           let q199 := q198 + q22
                                           let q200 := q199 + q183
                                           let q201 := q200 + q135
                                           let q202 : ℝ := Nat.cast (cellsV u)
                                           have q203 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q202)
                                           have q204 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q12) (HeckeWeil.Money.NormLemma.rr q202)
                                           let q209 := HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 99 0)) + (q11 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 q14)
                                           let q210 := q188 + q209
                                           let q211 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + q210
                                           let q212 := q200 + (q134 + (HeckeWeil.Money.scale 320015780000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                           let q213 := q211 + q212
                                           have q214 := HeckeWeil.Money.payScale 875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242620000000 4096 q213 (q211 + q201) (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 _ q201 _ _
                                             (@HeckeWeil.Money.payRight 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 _ q135 q200 _
                                             (@HeckeWeil.Money.payRight 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 _ _ q134 _ q74)))
                                           have q215 := HeckeWeil.Money.payLeaf 30980250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910219500000000 16644250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004615117640000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) _ q215
                                           have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q216
                                           have q218 := HeckeWeil.Money.payLeft _ _ _ q212 _ (HeckeWeil.Money.payLeft _ _ _ q210 _ q217)
                                           let q219 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 47624500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013525337140000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + q210
                                           have q220 := HeckeWeil.Money.payScale 875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242620000000 19022 q213 (q219 + q212) (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) q218
                                           have q221 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                           have q223 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payLeaf 0 160007890000000 q31)
                                           have q224 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 160007890000000 (Real.log (Real.exp
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q223
                                           have q225 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payRight _ _ _ q200 _ q224)
                                           have q226 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 160007890000000 _ q212 q219 _ (@HeckeWeil.Money.payRight 160007890000000 _ _ q200 _
                                             (@HeckeWeil.Money.payRight 160007890000000 _ _ q134 _ q61))) q225 (@HeckeWeil.Money.DB.logPosLe _ q27 (@Real.exp_pos _) q127)
                                           have q227 := HeckeWeil.Money.payRight _ _ _ q219 _ (@HeckeWeil.Money.payRight 160007890000000 q33 _ q200 q29 (@HeckeWeil.Money.payLeft 160007890000000 q32 _ _ q29
                                             (@HeckeWeil.Money.payLeft 160007890000000 q30 q133 _ q29 q106)))
                                           have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 47624500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013525337140000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1))) _ (@HeckeWeil.Money.payLeft 160007890000000 q188 _ q209 q7 (@HeckeWeil.Money.payLeft 160007890000000 q180 _ q36 q7
                                             (@HeckeWeil.Money.payLeaf 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002147550930000000 160007890000000 q7)))
                                           have q229 := HeckeWeil.Money.payLeft _ _ _ (q200 + q33) _ q228
                                           have q233 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q147) _ (HeckeWeil.Money.payLeaf 0 1 q28)
                                           have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q233
                                           have q235 := HeckeWeil.Money.payRight _ _ _ q160 _ (HeckeWeil.Money.payLeaf 1 1 q147)
                                           have q236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q235
                                           have q241 := fun (q230 : q147 = q28) (q231 : q147 ≤ q3) => have q237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q234 q236 (HeckeWeil.Money.flipEq _ _ q230) :); have q240 := (fun (q232 : q3 < q28) =>
                                             have q238 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q147 q3 q236 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) q231)
                                             (@HeckeWeil.Money.payLt 0 _ _ _ q3 q28 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) q234 q232) :); (HeckeWeil.Money.crash _
                                             (HeckeWeil.Money.stepLT _ _ _ q237 q238) :) :); (HeckeWeil.Money.refuteLt _ _ q240 :)
                                           have q242 := HeckeWeil.Money.protectCut _ q241 (HeckeWeil.Money.DB.rpLog _ _ _ q169 q170) q175
                                           have q243 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q28) _ _ _ (HeckeWeil.Money.Bridge.right q3) (HeckeWeil.Money.DB.mulPP _ _ q120 q128) q242
                                           have q244 := HeckeWeil.Money.stepLL _ _ _ q226 (HeckeWeil.Money.payLe _ _ _ _ _ _ q227 q229 q243)
                                           have q245 := HeckeWeil.Money.payLeft _ _ _ q33 _
                                             (@HeckeWeil.Money.payLeft 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 _ q199 q183 q21
                                             (@HeckeWeil.Money.payRight 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 _ q22 q198 q21
                                             (@HeckeWeil.Money.payLeaf 0 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q21)))
                                           let q246 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 47624500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013525337140000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + (HeckeWeil.Money.scale 7168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002307558820000000 q7 + q36 + q209)
                                           have q247 := HeckeWeil.Money.payLeaf 0 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q24
                                           have q248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q247
                                           let q249 := HeckeWeil.Money.scale 0 q21
                                           let q250 := q198 + q249
                                           have q251 := HeckeWeil.Money.payLeft _ _ _ q33 _ (HeckeWeil.Money.payRight _ _ _ q250 _ q248)
                                           have q256 := fun (q252 : 0 < q4) => have q255 := (fun (q253 : q3 ≤ 0) => have q254 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q3) q253 :);
                                             (HeckeWeil.Money.absurdLe _ _ q254 q252 :) :); (HeckeWeil.Money.refuteLe _ _ q255 :)
                                           let q258 := Real.log (q2 ^ 100)
                                           let q264 := HeckeWeil.Money.scale 1 q20
                                           let q265 := q151 + q264
                                           let q266 := HeckeWeil.Money.scale 68 q28
                                           let q267 := HeckeWeil.Money.scale 1 q258
                                           let q268 := HeckeWeil.Money.scale 68 q147
                                           let q269 := q267 + q268
                                           let q270 := q266 + q269
                                           let q271 := q145 + q264
                                           let q272 := q271 + q270
                                           have q273 := HeckeWeil.Money.payScale 1 100 (q265 + q270) q272 q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 q151 q145 _ q3 (@HeckeWeil.Money.payLeaf 0 100 q3)))
                                           have q274 := HeckeWeil.Money.payLeft _ _ _ q268 _ (HeckeWeil.Money.payLeaf 1 1 q258)
                                           have q275 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payRight _ _ _ q266 _ q274)
                                           let q277 := HeckeWeil.Money.scale 2 q258
                                           have q278 := HeckeWeil.Money.payRight _ _ _ q277 _ (HeckeWeil.Money.payLeaf 68 68 q147)
                                           have q279 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q278)
                                           let q283 := HeckeWeil.Money.scale 68 q3
                                           let q284 := q283 + q264
                                           have q285 := HeckeWeil.Money.payRight _ _ _ q284 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q274)
                                           have q286 := HeckeWeil.Money.payRight _ _ _ q283 _ (HeckeWeil.Money.payLeaf 1 1 q20)
                                           let q287 := q160 + q269
                                           let q289 := q283 + HeckeWeil.Money.scale 2 q20
                                           have q290 := HeckeWeil.Money.payLeft _ _ _ q269 _ (HeckeWeil.Money.payLeaf 0 68 q28)
                                           have q291 := HeckeWeil.Money.payRight 68 q287 q270 q289 q28 q290
                                           have q293 := HeckeWeil.Money.payLeft _ _ _ q264 _ (HeckeWeil.Money.payLeaf 68 32 q3)
                                           have q294 := HeckeWeil.Money.payScale 1 32 (q284 + q270) q272 q3 (HeckeWeil.Money.payLeft _ _ _ q270 _ q293)
                                           have q299 := fun (q257 : q258 = q145) (q259 : q147 = q28) (q260 : q147 ≤ q3) (q261 : q258 ≤ q20) (q262 : 0 < q28) => have q276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q273 q275
                                             (HeckeWeil.Money.flipEq _ _ q257) :); have q280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 68 _ _ q265 q28 (@HeckeWeil.Money.payLeft 68 q160 q266 _ q28
                                             (@HeckeWeil.Money.payLeaf 0 68 q28))) q279 (HeckeWeil.Money.flipEq _ _ q259) :); have q281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q279 (@HeckeWeil.Money.payLeft 68 q265 _ _ q3
                                             (@HeckeWeil.Money.payLeft 68 q151 _ q264 q3 (@HeckeWeil.Money.payLeaf 0 68 q3))) q260 :); have q282 := (HeckeWeil.Money.stepLL _ _ _ q276 (HeckeWeil.Money.stepLL _ _ _ q280 q281) :);
                                             have q288 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q285 (HeckeWeil.Money.payLeft _ _ _ q287 _ q286) q261 :); have q292 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 68
                                             (q289 + q287)) q291 q262 :); have q298 := (fun (q263 : q20 < HeckeWeil.Money.scale 32 q3) => have q295 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                             (HeckeWeil.Money.payLeft _ _ _ q270 _ q286) q294 q263 :); have q296 := (HeckeWeil.Money.stepLT _ _ _ q288 (HeckeWeil.Money.stepTT _ _ _ q292 q295) :); (HeckeWeil.Money.crash _
                                             (HeckeWeil.Money.stepLT _ _ _ q282 q296) :) :); (HeckeWeil.Money.refuteLt _ _ q298 :)
                                           have q300 := HeckeWeil.Money.stepTL _ _ _ q171 (HeckeWeil.Money.flipEq _ _ q174)
                                           have q301 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                             (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q2 99))
                                           have q302 := HeckeWeil.Money.Translate.r_le _ _ _ _ q301 (HeckeWeil.Money.NormLemma.rr (P u))
                                           have q303 := HeckeWeil.Money.Translate.yes _ _ q302 (@And.left _ _ (@P_bounds u))
                                           have q304 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q300) q303
                                           have q305 := HeckeWeil.Money.protectCut _ q299 (HeckeWeil.Money.DB.powLog q2 100) (HeckeWeil.Money.DB.rpLog _ _ _ q169 q170) q175 q304 (HeckeWeil.Money.DB.mulPP _ _ q120 q128)
                                           have q306 := HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q3) _ (@HeckeWeil.Money.Bridge.dyadic _ q3 q7 (HeckeWeil.Money.Bridge.right q3) 5) _ _ _ (HeckeWeil.Money.Bridge.right q20)
                                             (HeckeWeil.Money.protectCut _ q256 q176) q305
                                           have q307 := (by norm_num : (@Eq ℝ (Nat.cast 1000001 / 10 ^ 6) (Nat.cast 1000001 * (10 ^ 6)⁻¹) :))
                                           have q308 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
                                           have q309 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
                                           have q310 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                                           have q311 := HeckeWeil.Money.NormLemma.tr _ _ _ q308 (HeckeWeil.Money.NormLemma.tr _ _ _ q309 q310)
                                           have q312 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q311
                                           have q313 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q312) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
                                           have q314 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q313
                                           have q315 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
                                           have q316 := HeckeWeil.Money.NormLemma.tr _ _ _ q307 (HeckeWeil.Money.NormLemma.tr _ _ _ q314 q315)
                                           have q317 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q316
                                           have q318 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q317
                                           have q319 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr q20) q318
                                           have q320 := HeckeWeil.Money.Translate.yes _ _ q319 (@And.right _ _ (@P_bounds u))
                                           have q321 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q246 _ q245) (HeckeWeil.Money.payRight _ _ _ q246 _ q251) (HeckeWeil.Money.DB.logPosLe _ _ q306 q320)
                                           have q322 := HeckeWeil.Money.payLeaf 26120500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006602660680000000 21504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) _ q322
                                           have q324 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q323
                                           let q325 := q37 + q209
                                           let q326 := q250 + q108 + q33
                                           have q327 := HeckeWeil.Money.payLeft _ _ _ q326 _ (HeckeWeil.Money.payLeft _ _ _ q325 _ q324)
                                           let q328 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 26120500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006602660680000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + q325
                                           have q329 := HeckeWeil.Money.payScale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 6 (q328 + q326)
                                             (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 47624500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013525337140000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + q325 + q326) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q327
                                           have q330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 47624500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013525337140000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1))) _ (@HeckeWeil.Money.payLeft 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q37 _ q209 q7
                                             (@HeckeWeil.Money.payLeft 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q8 _ q36 q7
                                             (@HeckeWeil.Money.payLeaf 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q7)))
                                           have q331 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q329 (HeckeWeil.Money.payLeft _ _ _ q326 _ q330)
                                           have q332 := HeckeWeil.Money.payLeaf 0 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000 q21
                                           have q333 := HeckeWeil.Money.payLeft _ _ _ q108 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q332)
                                           have q334 := HeckeWeil.Money.payRight _ _ _ q328 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q333)
                                           let q341 := HeckeWeil.Money.scale 36 q147
                                           let q342 := q267 + q341
                                           let q343 := HeckeWeil.Money.scale 36 q28 + q342
                                           let q344 := q271 + q343
                                           have q345 := HeckeWeil.Money.payScale 1 100 (q265 + q343) q344 q3 (@HeckeWeil.Money.payLeft 100 q265 q271 _ q3 (@HeckeWeil.Money.payLeft 100 q151 q145 q264 q3 (@HeckeWeil.Money.payLeaf 0 100 q3)))
                                           have q347 := HeckeWeil.Money.payRight _ _ _ q277 _ (HeckeWeil.Money.payLeaf 36 36 q147)
                                           have q348 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q347)
                                           have q352 := HeckeWeil.Money.payLeft _ _ _ q341 _ (HeckeWeil.Money.payLeaf 1 1 q258)
                                           have q353 := HeckeWeil.Money.payRight 1 q342 (q277 + q341) q160 q258 q352
                                           let q354 := HeckeWeil.Money.scale 36 q3
                                           let q355 := q354 + q264
                                           have q356 := HeckeWeil.Money.payRight _ _ _ q354 _ (HeckeWeil.Money.payLeaf 1 1 q20)
                                           let q357 := q160 + q342
                                           let q359 := q354 + HeckeWeil.Money.scale 2 q20
                                           have q360 := HeckeWeil.Money.payLeft _ _ _ q342 _ (HeckeWeil.Money.payLeaf 0 36 q28)
                                           have q362 := HeckeWeil.Money.payLeft _ _ _ q264 _ (HeckeWeil.Money.payLeaf 36 64 q3)
                                           have q363 := HeckeWeil.Money.payScale 1 64 (q355 + q343) q344 q3 (HeckeWeil.Money.payLeft _ _ _ q343 _ q362)
                                           have q368 := fun (q335 : q258 = q145) (q336 : q147 = q28) (q337 : q147 ≤ q3) (q338 : q258 ≤ q20) (q339 : 0 < q28) => have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q345
                                             (@HeckeWeil.Money.payRight 1 q343 _ q265 q258 (@HeckeWeil.Money.payRight 1 q342 _ _ q258 (@HeckeWeil.Money.payLeft 1 q267 q277 q341 q258 (HeckeWeil.Money.payLeaf 1 1 q258))))
                                             (HeckeWeil.Money.flipEq _ _ q335) :); have q349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 36 _ _ q265 q28 (@HeckeWeil.Money.payLeft 36 q160 _ _ q28
                                             (@HeckeWeil.Money.payLeaf 0 36 q28))) q348 (HeckeWeil.Money.flipEq _ _ q336) :); have q350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q348 (@HeckeWeil.Money.payLeft 36 q265 _ _ q3
                                             (@HeckeWeil.Money.payLeft 36 q151 _ q264 q3 (@HeckeWeil.Money.payLeaf 0 36 q3))) q337 :); have q351 := (HeckeWeil.Money.stepLL _ _ _ q346 (HeckeWeil.Money.stepLL _ _ _ q349 q350) :);
                                             have q358 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q355 _ q353) (HeckeWeil.Money.payLeft _ _ _ q357 _ q356) q338 :); have q361 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                             (HeckeWeil.Money.payZero 36 (q359 + q357)) (HeckeWeil.Money.payRight _ _ _ q359 _ q360) q339 :); have q367 := (fun (q340 : q20 ≤ HeckeWeil.Money.scale 64 q3) =>
                                             have q364 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q343 _ q356) q363 q340 :); have q365 := (HeckeWeil.Money.stepLT _ _ _ q358
                                             (HeckeWeil.Money.stepTL _ _ _ q361 q364) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q351 q365) :) :); (HeckeWeil.Money.refuteLe _ _ q367 :)
                                           have q369 := HeckeWeil.Money.protectCut _ q368 (HeckeWeil.Money.DB.powLog q2 100) (HeckeWeil.Money.DB.rpLog _ _ _ q169 q170) q175 q304 (HeckeWeil.Money.DB.mulPP _ _ q120 q128)
                                           have q370 := HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q3) _ (@HeckeWeil.Money.Bridge.dyadic _ q3 q7 (HeckeWeil.Money.Bridge.right q3) 6) _ _ _ (HeckeWeil.Money.Bridge.right q20)
                                             (HeckeWeil.Money.protectCut _ q256 q176) q369
                                           have q371 := HeckeWeil.Money.stepLT _ _ _ q321 (HeckeWeil.Money.payLt _ _ _ _ _ _ q331 q334 q370)
                                           have q372 := HeckeWeil.Money.payLeft _ _ _ q108 _
                                             (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q198 _ q22 q19
                                             (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q19))
                                           have q373 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 26120500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006602660680000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001153779410000000
                                             (Real.log 1)) + q38) _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q372)
                                           have q379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1 q13)
                                           have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q202) _ q379
                                           let q381 := HeckeWeil.Money.scale 1 q12
                                           let q382 := HeckeWeil.Money.scale 6932 1 + q381
                                           let q384 := HeckeWeil.Money.scale 1 1 + q381
                                           let q385 := HeckeWeil.Money.scale 2 q202
                                           let q386 := HeckeWeil.Money.scale 0 q13
                                           let q387 := q385 + (q386 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           let q388 := q384 + q387
                                           have q389 := HeckeWeil.Money.payScale 1 6931 q388 (q382 + q387) 1 (@HeckeWeil.Money.payLeft 6931 _ q382 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ q381 _ (@HeckeWeil.Money.payLeaf 1 6931 _)))
                                           have q390 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q391 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q386 _ q390)
                                           have q392 := HeckeWeil.Money.payScale 1 10000 q388 (q384 + (q385 + (q386 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                             (HeckeWeil.Money.payRight _ _ _ q384 _ q391)
                                           have q394 := HeckeWeil.Money.payScale 1 6932 q388 (HeckeWeil.Money.scale 6933 1 + q381 + q387) 1 (@HeckeWeil.Money.payLeft 6932 q384 _ q387 _ (@HeckeWeil.Money.payLeft 6932 _ _ q381 _
                                             (@HeckeWeil.Money.payLeaf 1 6932 _)))
                                           have q395 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q387 q382 q202 (@HeckeWeil.Money.payLeft 1 _ q385 _ q202 (@HeckeWeil.Money.payLeaf 1 1 q202)))
                                             (@HeckeWeil.Money.payLeft 1 q382 _ q387 _ (@HeckeWeil.Money.payLeft 1 _ _ q381 _ (@HeckeWeil.Money.payLeaf 6932 1 _)))
                                           have q401 := fun (q374 : q13 ≤ q202) (q375 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q376 : HeckeWeil.Money.scale 10000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q377 : q202 + 1 ≤ q12) => have q383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q382 _ q380)
                                             (@HeckeWeil.Money.payRight 1 _ _ q382 q202 (@HeckeWeil.Money.payLeft 1 _ _ _ q202 (@HeckeWeil.Money.payLeaf 1 1 q202))) q374 :); have q393 := (HeckeWeil.Money.stepLT _ _ _ q383
                                             (HeckeWeil.Money.payLt _ _ _ _ _ _ q389 q392 q375) :); have q396 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q395 (@HeckeWeil.Money.payLeft 1 q382 _ _ q12 (@HeckeWeil.Money.payRight 1 q381 _ _ q12
                                             (@HeckeWeil.Money.payLeaf 1 1 q12))) q377 :); have q400 := (fun (q378 : q12 < q13) => have q397 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q382 _ _ q12
                                             (@HeckeWeil.Money.payRight 1 q381 _ _ q12 (@HeckeWeil.Money.payLeaf 1 1 q12))) (HeckeWeil.Money.payRight _ _ _ q382 _ q380) q378 :); have q398 := (HeckeWeil.Money.stepTT _ _ _
                                             (HeckeWeil.Money.payLt _ _ _ _ _ _ q392 q394 q376) (HeckeWeil.Money.stepLT _ _ _ q396 q397) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q393 q398) :) :);
                                             (HeckeWeil.Money.refuteLt _ _ q400 :)
                                           have q402 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 69)
                                           have q403 := HeckeWeil.Money.NormLemma.tr _ _ _ q402 (HeckeWeil.Money.NormLemma.rpnat q4 69)
                                           have q404 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 70) q403
                                           have q405 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q12) q404
                                           have q406 := HeckeWeil.Money.NormLemma.tr _ _ _ q405 (HeckeWeil.Money.NormLemma.ticomm q12 q9)
                                           have q407 := HeckeWeil.Money.Translate.r_le _ _ _ _ q406 (HeckeWeil.Money.NormLemma.rr q202)
                                           have q408 := HeckeWeil.Money.Translate.yes _ _ q407 (@And.left _ _ (@cells_boundsV u))
                                           have q413 := HeckeWeil.Money.payLeaf 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000 160007890000000 (Real.log 1)
                                           have q414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 26120500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006602660680000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q413
                                           have q415 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q414
                                           let q416 := q109 + q33
                                           have q417 := HeckeWeil.Money.payLeft _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q415)
                                           have q418 := HeckeWeil.Money.payLeaf 26120500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006602660680000000 320015780000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q419 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) _ q418
                                           have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q419
                                           have q421 := HeckeWeil.Money.payLeft _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q420)
                                           let q422 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 26120500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) + q38
                                           have q423 := HeckeWeil.Money.payScale 160007890000000 2 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 26120500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006602660680000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) + q38 + q416) (q422 + q416) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q421
                                           have q424 := HeckeWeil.Money.payRight _ _ _ q422 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q99)
                                           have q425 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q439 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 2835840000000 2835840 q5)
                                           let q440 := HeckeWeil.Money.scale 2835840000000 q7
                                           have q441 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 19871911562500 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q440 _ q439)
                                           let q442 := HeckeWeil.Money.scale 40512 q10
                                           let q443 := HeckeWeil.Money.scale 40512 q14
                                           let q444 := q443 + HeckeWeil.Money.scale 40512 q19
                                           let q445 := HeckeWeil.Money.scale 2835840000000 q21
                                           let q446 := HeckeWeil.Money.scale 2835840000000 q24
                                           let q447 := q445 + q446
                                           let q448 := q447 + (HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                           let q449 := q442 + q444 + q448
                                           let q450 := HeckeWeil.Money.scale 2835840000000 q5
                                           let q451 := q440 + (q450 + HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                           let q452 := HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 19871911562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q451
                                           let q453 := HeckeWeil.Money.scale 2835842835840 q5 + HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                           let q454 := q440 + q453
                                           have q455 := HeckeWeil.Money.payScale 40512 70 (q452 + q449) (HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 19871911562500 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q454 + q449) q5 (HeckeWeil.Money.payLeft _ _ _ q449 _ q441)
                                           have q456 := HeckeWeil.Money.payRight _ _ _ q452 _ (@HeckeWeil.Money.payLeft 40512 _ _ q448 q10 (@HeckeWeil.Money.payLeft 40512 q442 _ q444 q10 (@HeckeWeil.Money.payLeaf 40512 40512 q10)))
                                           have q458 := HeckeWeil.Money.payLeaf 0 2835840000000 (Real.log 1)
                                           have q459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19871911562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q458
                                           have q460 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1) _ q459
                                           let q461 := HeckeWeil.Money.scale 81024 q10
                                           let q462 := q461 + q444
                                           let q463 := q462 + q448
                                           have q464 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payLeft _ _ _ q451 _ q460)
                                           have q466 := HeckeWeil.Money.payLeaf 0 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                           have q467 := HeckeWeil.Money.payRight _ _ _ q440 _ (HeckeWeil.Money.payRight _ _ _ q450 _ q466)
                                           have q468 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 19871911562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0
                                             (Real.log 1))) _ q467
                                           have q469 := HeckeWeil.Money.payLeaf 2835840000000 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                           have q470 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q469
                                           have q471 := HeckeWeil.Money.payRight _ _ _ q462 _ (HeckeWeil.Money.payRight _ _ _ q447 _ q470)
                                           let q472 := q440 + (q450 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                           let q473 := HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 19871911562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + q472
                                           let q474 := q462 + (q447 + (HeckeWeil.Money.scale 5671680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           let q475 := q473 + q474
                                           have q476 := HeckeWeil.Money.payScale 2835840000000 1 (q473 + q463) q475 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q473 _ q471)
                                           have q477 := HeckeWeil.Money.payLeaf 2835840000000 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                           have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5671680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q477
                                           have q479 := HeckeWeil.Money.payRight _ _ _ q462 _ (HeckeWeil.Money.payRight _ _ _ q447 _ q478)
                                           have q480 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q476 (HeckeWeil.Money.payRight _ _ _ q473 _ q479)
                                           have q483 := HeckeWeil.Money.payLeaf 19871911562500 5671680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q484 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q483
                                           have q485 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1) _ q484
                                           have q486 := HeckeWeil.Money.payLeft _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q472 _ q485)
                                           have q487 := HeckeWeil.Money.payScale 2835840000000 2 q475 (HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 25543591562500 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + q472 + q474) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q486
                                           have q488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25543591562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q458
                                           have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1) _ q488
                                           have q490 := HeckeWeil.Money.payLeft _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q472 _ q489)
                                           have q492 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 2835840000000 q5)
                                           have q493 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 25543591562500 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q440 _ q492)
                                           have q494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 25543591562500 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 2835840000000 _ _ q440 _
                                             (@HeckeWeil.Money.payRight 2835840000000 _ _ q138 _ q466))
                                           have q495 := HeckeWeil.Money.payLeaf 2835840000000 2835840000000 q7
                                           let q496 := q138 + HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                           have q497 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 25543591562500 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q496 _ q495)
                                           have q498 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q494) (HeckeWeil.Money.payLeft _ _ _ q474 _ q497)
                                           have q500 := HeckeWeil.Money.payRight _ _ _ q445 _ (HeckeWeil.Money.payLeaf 0 2835840000000 q24)
                                           have q501 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5671680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q500
                                           let q502 := HeckeWeil.Money.scale 5671680000000 q7
                                           let q503 := HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 25543591562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000
                                             (Real.log 1)) + (q502 + q496)
                                           have q504 := HeckeWeil.Money.payRight _ _ _ q503 _ (HeckeWeil.Money.payRight _ _ _ q462 _ q501)
                                           let q505 := q445 + q182
                                           let q506 := q505 + (HeckeWeil.Money.scale 5671680000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                           let q507 := q462 + q506
                                           let q508 := q503 + q507
                                           have q509 := HeckeWeil.Money.payScale 2835840 1000000 q508 (q503 + q474) q24 q504
                                           have q510 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 2835842835840 q5)
                                           have q511 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 25543591562500 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q502 _ q510)
                                           let q512 := q502 + q453
                                           let q513 := HeckeWeil.Money.scale 714217890625 1 + (HeckeWeil.Money.scale 25543591562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q512
                                           have q514 := HeckeWeil.Money.payScale 2835840 1000001 q508 (q513 + q507) q5 (HeckeWeil.Money.payLeft _ _ _ q507 _ q511)
                                           have q517 := HeckeWeil.Money.payLeft _ _ _ (q443 + q198) _ (HeckeWeil.Money.payLeaf 40512 40512 q10)
                                           have q518 := HeckeWeil.Money.payRight _ _ _ q513 _ (HeckeWeil.Money.payLeft _ _ _ q506 _ q517)
                                           have q519 := HeckeWeil.Money.payRight _ _ _ q443 _ (HeckeWeil.Money.payLeaf 0 40512 q19)
                                           have q520 := HeckeWeil.Money.payRight 40512 (q443 + q198) q444 q461 q19 q519
                                           have q521 := HeckeWeil.Money.payRight _ _ _ q513 _ (HeckeWeil.Money.payLeft _ _ _ q506 _ q520)
                                           have q522 := HeckeWeil.Money.payLeft _ _ _ q506 _ (@HeckeWeil.Money.payRight 40512 _ _ q442 q14 (@HeckeWeil.Money.payLeft 40512 q443 _ q198 q14 (@HeckeWeil.Money.payLeaf 40512 40512 q14)))
                                           have q524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25543591562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) _
                                             (HeckeWeil.Money.payLeaf 0 714217890625 1)
                                           let q525 := q442 + (HeckeWeil.Money.scale 81024 q14 + q198)
                                           let q526 := q525 + q506
                                           have q527 := HeckeWeil.Money.payLeft _ _ _ q526 _ (HeckeWeil.Money.payLeft _ _ _ q512 _ q524)
                                           let q528 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 25543591562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q512 + q526
                                           have q529 := HeckeWeil.Money.payScale 103046875 6931 q528 (q513 + q526) 1 q527
                                           have q530 := HeckeWeil.Money.payLeaf 25543591562500 1030468750000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q531 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log 1)) _ q530
                                           have q532 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q531
                                           have q533 := HeckeWeil.Money.payLeft _ _ _ q526 _ (HeckeWeil.Money.payLeft _ _ _ q512 _ q532)
                                           let q534 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 26574060312500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q512
                                           let q535 := q534 + q526
                                           have q536 := HeckeWeil.Money.payScale 103046875 10000 q528 q535 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q533
                                           let q537 := q525 + (q505 + (HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           let q538 := q534 + q537
                                           have q539 := HeckeWeil.Money.payScale 692343750 4096 q538 q535 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 2835840000000 _ q526 q534 _
                                             (@HeckeWeil.Money.payRight 2835840000000 _ q506 q525 _ (@HeckeWeil.Money.payRight 2835840000000 _ _ q505 _ q470)))
                                           have q540 := HeckeWeil.Money.payLeaf 26574060312500 13169762812500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q541 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log 1)) _ q540
                                           have q542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q541
                                           have q543 := HeckeWeil.Money.payLeft _ _ _ q537 _ (HeckeWeil.Money.payLeft _ _ _ q512 _ q542)
                                           let q544 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 39743823125000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q512
                                           have q545 := HeckeWeil.Money.payScale 692343750 19022 q538 (q544 + q537) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q543
                                           have q547 := HeckeWeil.Money.payLeft _ _ _ q182 _ (HeckeWeil.Money.payLeaf 0 2835840000000 q21)
                                           have q548 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q547
                                           have q549 := HeckeWeil.Money.payRight _ _ _ q544 _ (HeckeWeil.Money.payRight _ _ _ q525 _ q548)
                                           have q550 := HeckeWeil.Money.payRight _ _ _ q249 _ (HeckeWeil.Money.payLeaf 0 2835840000000 q24)
                                           have q551 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))) _ q550
                                           have q552 := HeckeWeil.Money.payRight _ _ _ q544 _ (HeckeWeil.Money.payRight _ _ _ q525 _ q551)
                                           have q553 := HeckeWeil.Money.payLeaf 22728783125000 17015040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q554 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log 1)) _ q553
                                           have q555 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q554
                                           let q556 := q525 + (q249 + q446 + (HeckeWeil.Money.scale 2835840000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 3 0))))
                                           have q557 := HeckeWeil.Money.payLeft _ _ _ q556 _ (HeckeWeil.Money.payLeft _ _ _ q454 _ q555)
                                           let q558 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 22728783125000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q454
                                           have q559 := HeckeWeil.Money.payScale 2835840000000 6 (q558 + q556) (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 39743823125000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q454 + q556) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q557
                                           have q560 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q559 (@HeckeWeil.Money.payLeft 2835840000000 _ q544 q556 q7 (@HeckeWeil.Money.payRight 2835840000000 q454 q512 _ q7
                                             (@HeckeWeil.Money.payLeft 2835840000000 q440 q502 q453 q7 q495)))
                                           have q561 := HeckeWeil.Money.payRight _ _ _ q558 _ (@HeckeWeil.Money.payRight 2835840000000 _ q448 q525 q21 (@HeckeWeil.Money.payLeft 2835840000000 _ q447 _ q21
                                             (@HeckeWeil.Money.payLeft 2835840000000 q249 q445 q446 q21 (HeckeWeil.Money.payLeaf 0 2835840000000 q21))))
                                           have q563 := HeckeWeil.Money.payLeft _ _ _ q448 _ (@HeckeWeil.Money.payRight 40512 _ _ q442 q14 (@HeckeWeil.Money.payLeft 40512 q443 _ q198 q14 (@HeckeWeil.Money.payLeaf 40512 40512 q14)))
                                           have q565 := HeckeWeil.Money.payLeaf 19871911562500 2856871562500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q566 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835840000000 (Real.log 1)) _ q565
                                           have q567 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q566
                                           have q568 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payLeft _ _ _ q454 _ q567)
                                           have q569 := HeckeWeil.Money.payScale 714217890625 4 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 19871911562500 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2835840000000 (Real.log 1)) + q454 + q449) (q558 + q449) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q568
                                           have q575 := fun (q426 : q10 = HeckeWeil.Money.scale 70 q5) (q427 : Real.log 1 = 0) (q428 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q429 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q430 : q5 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q7) (q431 : HeckeWeil.Money.scale 1000000 q24 = HeckeWeil.Money.scale 1000001 q5)
                                             (q432 : q14 = q10 + q19) (q433 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q434 : HeckeWeil.Money.scale 4096 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q435 : q21 ≤ q24) (q436 : HeckeWeil.Money.scale 6 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + q7 < q21) (q437 : q14 ≤ q19) => have q457 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q455 q456 (@HeckeWeil.Money.flipEq q10 _ q426) :);
                                             have q465 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q464 (@HeckeWeil.Money.payZero 2835840000000 _) (HeckeWeil.Money.weakenEq _ _ q427) :); have q481 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (HeckeWeil.Money.payLeft _ _ _ q463 _ q468) q480 (@HeckeWeil.Money.weakenEq _ _ q428) :); have q482 := (HeckeWeil.Money.stepLL _ _ _ q457 (HeckeWeil.Money.stepLL _ _ _ q465 q481) :);
                                             have q491 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q473 _ q479) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q487 q490) (@HeckeWeil.Money.weakenEq _ _ q429) :);
                                             have q499 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q493) q498 (@HeckeWeil.Money.weakenEq q5 _ q430) :);
                                             have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q509 q514 (@HeckeWeil.Money.weakenEq _ _ q431) :); have q516 := (HeckeWeil.Money.stepLL _ _ _ q491 (HeckeWeil.Money.stepLL _ _ _ q499 q515) :);
                                             have q523 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q518 q521) (HeckeWeil.Money.payRight _ _ _ q513 _ q522) (@HeckeWeil.Money.flipEq q14 _ q432) :);
                                             have q546 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q529 q536 q433) (HeckeWeil.Money.payLe _ _ _ _ _ _ q539 q545 q434) :); have q562 := (HeckeWeil.Money.stepLT _ _ _
                                             (HeckeWeil.Money.payLe _ _ _ _ _ _ q549 q552 q435) (HeckeWeil.Money.payLt _ _ _ _ _ _ q560 q561 q436) :); have q564 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (HeckeWeil.Money.payRight _ _ _ q558 _ q563) (@HeckeWeil.Money.payRight 40512 _ q449 q558 q19 (@HeckeWeil.Money.payLeft 40512 _ _ q448 q19
                                             (@HeckeWeil.Money.payRight 40512 _ q444 q442 q19 q519))) q437 :); have q574 := (fun (q438 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                             have q570 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q569 (@HeckeWeil.Money.payLeft 714217890625 _ _ q449 _ (@HeckeWeil.Money.payLeft 714217890625 _ _ q454 _
                                             (@HeckeWeil.Money.payLeft 714217890625 _ _ _ _ (HeckeWeil.Money.payLeaf 0 714217890625 1)))) q438 :); have q571 := (HeckeWeil.Money.stepTT _ _ _ q562 (HeckeWeil.Money.stepLT _ _ _ q564 q570) :);
                                             have q572 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q523 q546) q571 :); have q573 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q482 q516) q572 :);
                                             (HeckeWeil.Money.crash _ q573 :) :); (HeckeWeil.Money.refuteLt _ _ q574 :)
                                           have q576 := HeckeWeil.Money.DB.rpQ _ 1000000 999999 (HeckeWeil.Money.relax _ _ q176)
                                           have q580 := HeckeWeil.Money.payLeaf 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000 2308250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q581 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) _ q580
                                           have q582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q581
                                           have q583 := HeckeWeil.Money.payLeft _ _ _ q34 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q582)
                                           let q584 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 160007890000000
                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 23812250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006922676460000000
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993771520000000
                                             (Real.log 1)) + q38 + q34
                                           have q585 := HeckeWeil.Money.payScale 230825000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q584 (q422 + q34) (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) q583
                                           have q586 := HeckeWeil.Money.payScale 230825000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q584 q39 1
                                             (@HeckeWeil.Money.payLeft 1600078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q34 _
                                             (@HeckeWeil.Money.payLeft 1600078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q38 _ q46))
                                           have q587 := HeckeWeil.Money.payLt _ _ _ _ _ _ q585 q586 HeckeWeil.Money.LogConst.upper
                                           have q591 := fun (q1 : ¬rowsV u ≤ cellsV u) => have q205 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q204 q1) :); have q206 := (HeckeWeil.Money.DB.mulPP _ _
                                             (HeckeWeil.Money.DB.evenPos _ 70 q176) (HeckeWeil.Money.stepLT _ _ _ q203 q205) :); have q207 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q206) :);
                                             have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q195 (HeckeWeil.Money.payLeft _ _ _ q201 _ q197) q207 :); have q222 := (HeckeWeil.Money.stepLL _ _ _ q208
                                             (HeckeWeil.Money.payLe _ _ _ _ _ _ q214 q220 q221) :); have q409 := (HeckeWeil.Money.Translate.n_gap _ _ _ _ (HeckeWeil.Money.NormLemma.rr q202) (HeckeWeil.Money.NormLemma.rr q12) q205 :);
                                             have q410 := (HeckeWeil.Money.protectCut _ q401 q408 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper q409 :); have q411 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                             (HeckeWeil.Money.Bridge.right q13) _ _ _ (HeckeWeil.Money.Bridge.right q12) q206 q410 :); have q412 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                             (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ q328 _ q14
                                             (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q38 q325 _ q14
                                             (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 q16 q209 q37 q14 q196))) q373 q411 :);
                                             have q577 := (HeckeWeil.Money.protectCut _ q575 (HeckeWeil.Money.DB.powLog q4 70) Real.log_one (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                             (HeckeWeil.Money.DB.mulLogP _ _ q176) q576 (HeckeWeil.Money.DB.mulLogP _ _ q206) HeckeWeil.Money.LogConst.lower q221 (HeckeWeil.Money.DB.logPosLe _ _ q306 q320) q370 q411 :);
                                             have q578 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                             (HeckeWeil.Money.Bridge.dyadic _ _ _ q425 2) HeckeWeil.Money.DB.onePos q577 :); have q579 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q417 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q423 q424) q578 :);
                                             have q588 := (HeckeWeil.Money.stepLT _ _ _ q412 (HeckeWeil.Money.stepLT _ _ _ q579 q587) :); have q589 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q222 q244)
                                             (HeckeWeil.Money.stepTT _ _ _ q371 q588) :); have q590 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q70 q193) q589 :); (HeckeWeil.Money.crash _ q590 :)
                                           exact Classical.byContradiction q591)

instance : NeZero (cellsV u) := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                     let q3 := Real.log (Nat.cast (Param.r u.base))
                                     let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                     let q5 := HeckeWeil.Money.scale 1 q4
                                     let q6 := HeckeWeil.Money.scale 100 q3
                                     let q8 : ℝ := Nat.cast u.base.t
                                     let q9 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
                                     let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q8
                                     let q14 := HeckeWeil.Money.scale 100 q9
                                     let q15 := HeckeWeil.Money.scale 100 q10 + q14
                                     let q16 := HeckeWeil.Money.scale 0 q3 + q5 + q15
                                     let q17 := q6 + q5 + q15
                                     have q18 := HeckeWeil.Money.payScale 1 100 q16 q17 q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 _ q6 q5 q3 (@HeckeWeil.Money.payLeaf 0 100 q3)))
                                     let q19 := HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4
                                     have q20 := HeckeWeil.Money.payScale 1 1 q16 (q19 + q15) q4 (@HeckeWeil.Money.payLeft 1 _ _ q15 q4 (@HeckeWeil.Money.payRight 1 q5 _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                                     have q22 := HeckeWeil.Money.payLeft _ _ _ q14 _ (HeckeWeil.Money.payLeaf 0 100 q10)
                                     have q23 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q10) _ (HeckeWeil.Money.payLeaf 100 100 q9)
                                     have q26 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                     have q31 := fun (q2 : q5 = q6) (q7 : q9 = q10) (q11 : q9 ≤ q3) (q12 : 0 < q10) => have q21 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q18 q20 (HeckeWeil.Money.flipEq _ _ q2) :);
                                       have q24 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q19 _ q22) (HeckeWeil.Money.payRight _ _ _ q19 _ q23) (HeckeWeil.Money.flipEq _ _ q7) :);
                                       have q25 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q19 _ q23) (@HeckeWeil.Money.payLeft 100 q19 _ _ q3 (@HeckeWeil.Money.payLeft 100 _ q6 _ q3
                                       (@HeckeWeil.Money.payLeaf 0 100 q3))) q11 :); have q30 := (fun (q13 : q4 ≤ 0) => have q27 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q26)
                                       (HeckeWeil.Money.payZero 1 q17) q13 :); have q28 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q10 (@HeckeWeil.Money.payZero 100 _)
                                       (@HeckeWeil.Money.payRight 100 _ q15 _ q10 q22) q12) q27 :); have q29 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q21 q24) (HeckeWeil.Money.stepLT _ _ _ q25 q28) :);
                                       (HeckeWeil.Money.crash _ q29 :) :); (HeckeWeil.Money.refuteLe _ _ q30 :)
                                     have q32 := HeckeWeil.Money.NormLemma.ticomm q8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                     have q33 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                     have q34 := HeckeWeil.Money.DB.rpPos _ q8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                     have q35 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                     have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                       (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q8)))
                                     have q37 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q35 q36) (Param.r_eq u.base)
                                     have q38 := HeckeWeil.Money.DB.logPosLe _ _ q34 (HeckeWeil.Money.flipEq _ _ q37)
                                     have q47 := fun (q39 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q40 : HeckeWeil.Money.scale 10000 (Real.log
                                       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q42 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                       (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q39 :); have q43 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                       (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q40 :); have q46 := (fun
                                       (q41 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q44 := (HeckeWeil.Money.stepTL _ _ _ q43 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                       (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q41) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q42 q44) :) :); (HeckeWeil.Money.refuteLe _ _ q46 :)
                                     have q48 := HeckeWeil.Money.protectCut _ q47 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                     have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                       (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                     have q51 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q50
                                     have q52 := HeckeWeil.Money.NormLemma.tr _ _ _ q51 (@HeckeWeil.Money.NormLemma.ti1' _)
                                     have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q52
                                     have q54 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q53) (HeckeWeil.Money.NormLemma.rr q8)
                                     have q55 := HeckeWeil.Money.Translate.yes _ _ q54 (Param.t_big u.base)
                                     have q56 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q55
                                     have q57 := HeckeWeil.Money.protectCut _ q31 (HeckeWeil.Money.DB.mulScale 99 0 q3) (HeckeWeil.Money.DB.rpLog _ _ _ q32 q33) q38 (HeckeWeil.Money.DB.mulPP _ _ q48 q56)
                                     have q58 := HeckeWeil.Money.stepTL _ _ _ q34 (HeckeWeil.Money.flipEq _ _ q37)
                                     have q59 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                       (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q35 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                     have q60 := HeckeWeil.Money.Translate.r_le _ _ _ _ q59 (HeckeWeil.Money.NormLemma.rr (P u))
                                     have q61 := HeckeWeil.Money.Translate.yes _ _ q60 (@And.left _ _ (@P_bounds u))
                                     have q62 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q58) q61
                                     have q63 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                     have q64 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
                                     have q65 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q63 q64)
                                     have q66 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q65
                                     have q67 := HeckeWeil.Money.NormLemma.tr _ _ _ q66 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
                                     have q68 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q67
                                     have q69 := HeckeWeil.Money.NormLemma.rr (Nat.cast (rowsV u))
                                     have q70 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q68 q69) (@And.left _ _ (@rows_boundsV u))
                                     have q71 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q62) q70
                                     have q72 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 70 q57) q71
                                     have q73 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 69)
                                     have q74 := HeckeWeil.Money.NormLemma.tr _ _ _ q73 (HeckeWeil.Money.NormLemma.rpnat q4 69)
                                     have q75 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 70) q74
                                     have q76 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q69 q75
                                     have q77 := HeckeWeil.Money.NormLemma.tr _ _ _ q76 (@HeckeWeil.Money.NormLemma.ticomm _ _)
                                     have q78 := HeckeWeil.Money.NormLemma.rr (Nat.cast (cellsV u))
                                     have q79 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q77 q78) (@And.left _ _ (@cells_boundsV u))
                                     have q80 := HeckeWeil.Money.Translate.n_eq _ _ _ _ q78 HeckeWeil.Money.Translate.nzero
                                     have q83 := fun (q1 : ¬cellsV u ≠ 0) => have q81 := (HeckeWeil.Money.Translate.yes _ _ q80 (HeckeWeil.Money.Translate.nnpos _ q1) :);
                                       (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.stepTL _ _ _ q72 q79) (HeckeWeil.Money.weakenEq _ _ q81) :)
                                     exact Classical.byContradiction q83)⟩

/-- Grid side length for seed schedule. Also used as refinement
for absorption. -/
def seedGridV : ℕ := upDy (u.R * u.L ^ 5000)

lemma seedGrid_boundsV :
    u.R * u.L ^ 5000 ≤ seedGridV u ∧ (seedGridV u : ℝ) ≤ 2 * (u.R * u.L ^ 5000) := by
  exact upDy_facts (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : ℝ := Nat.cast (R u)
                        let q3 := Real.log (Nat.cast (Param.r u.base))
                        let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                        let q5 := HeckeWeil.Money.scale 1 q4
                        let q6 := HeckeWeil.Money.scale 0 q3 + q5
                        let q7 : ℝ := Nat.cast u.base.t
                        let q8 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q7
                        let q9 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7))
                        let q10 := HeckeWeil.Money.scale 100 q8 + q9
                        let q11 := q6 + q10
                        let q12 := HeckeWeil.Money.scale 100 q3
                        let q13 := q12 + q5
                        have q14 := HeckeWeil.Money.payScale 1 100 q11 (q13 + q10) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                        let q15 := HeckeWeil.Money.scale 2 q4
                        let q16 := HeckeWeil.Money.scale 0 q3 + q15
                        have q17 := HeckeWeil.Money.payScale 1 1 q11 (q16 + q10) q4 (@HeckeWeil.Money.payLeft 1 q6 _ q10 q4 (@HeckeWeil.Money.payRight 1 q5 _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                        have q18 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                        have q19 := HeckeWeil.Money.NormLemma.ticomm q7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q20 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                        have q21 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q19 q20)
                        have q22 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ q10 q16 q8 (@HeckeWeil.Money.payLeft 100 _ _ q9 q8 (@HeckeWeil.Money.payLeaf 0 100 q8))) (@HeckeWeil.Money.payRight 100 _ _ q16 _
                          (@HeckeWeil.Money.payRight 100 q9 _ _ _ (@HeckeWeil.Money.payLeaf 100 100 _))) q21
                        have q23 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q17 q18) q22
                        have q24 := HeckeWeil.Money.DB.rpPos _ q7 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                        have q25 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                        have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7
                          (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q7)))
                        have q27 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q25 q26) (Param.r_eq u.base)
                        have q28 := HeckeWeil.Money.DB.logPosLe _ _ q24 (HeckeWeil.Money.flipEq _ _ q27)
                        have q29 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q7) :)
                        let q30 := HeckeWeil.Money.scale 0 q8
                        have q31 := HeckeWeil.Money.payRight _ _ _ q16 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q29)
                        have q32 := HeckeWeil.Money.payLeft _ _ _ q15 _ (HeckeWeil.Money.payLeaf 0 100 q3)
                        let q33 := q12 + q15
                        let q34 := q30 + q9
                        have q35 := HeckeWeil.Money.payLe _ _ _ _ _ _ q31 (HeckeWeil.Money.payLeft 100 q16 q33 q34 q3 q32) q28
                        have q36 := HeckeWeil.Money.payLeft 100 q30 (HeckeWeil.Money.scale 100 q8) q9 q8 (HeckeWeil.Money.payLeaf 0 100 q8)
                        have q45 := fun (q37 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q38 : HeckeWeil.Money.scale 10000 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q40 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                          (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q37 :);
                          have q41 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                          (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q38 :); have q44 := (fun (q39 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                          have q42 := (HeckeWeil.Money.stepTL _ _ _ q41 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                          (@HeckeWeil.Money.payZero 10000 _) q39) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q40 q42) :) :); (HeckeWeil.Money.refuteLe _ _ q44 :)
                        have q46 := HeckeWeil.Money.protectCut _ q45 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                        have q47 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        have q48 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                          (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                        have q49 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q48
                        have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ q49 (@HeckeWeil.Money.NormLemma.ti1' _)
                        have q51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q50
                        have q52 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q51) (HeckeWeil.Money.NormLemma.rr q7)
                        have q53 := HeckeWeil.Money.Translate.yes _ _ q52 (Param.t_big u.base)
                        have q54 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q53
                        have q55 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 (q33 + q34)) (HeckeWeil.Money.payRight _ _ _ q33 _ q36) (HeckeWeil.Money.DB.mulPP _ _ q46 q54)
                        have q56 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                        let q58 := q4 ^ 5000
                        have q62 := fun (q57 : q58 ≤ 0) => have q61 := (fun (q59 : 0 < q4) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 5000 q59) q57 :); (HeckeWeil.Money.refuteLt _ _ q61 :)
                        let q64 := q58 * q2
                        have q69 := fun (q63 : q64 ≤ 0) (q65 : 0 < q2) => have q68 := (fun (q66 : 0 < q58) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q66 q65) q63 :); (HeckeWeil.Money.refuteLt _ _ q68 :)
                        let q71 := q4 ^ HeckeWeil.Money.NormLemma.qp 8 9
                        let q72 := Real.log q71
                        let q73 := Real.log q4
                        let q76 := Real.log q2
                        let q87 := Real.log q58
                        let q89 := Real.log q3
                        let q90 := HeckeWeil.Money.scale 204800000 q89
                        have q91 := HeckeWeil.Money.payRight _ _ _ q90 _ (HeckeWeil.Money.payLeaf 184320000 20480000 q73)
                        have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) _ q91
                        let q93 := HeckeWeil.Money.scale 4096 q71
                        let q94 := HeckeWeil.Money.scale 4096 q76
                        let q95 := HeckeWeil.Money.scale 6537337081980 1 + (q93 + q94)
                        let q96 := HeckeWeil.Money.scale 4096 q87
                        let q97 := Real.log q64
                        let q98 := HeckeWeil.Money.scale 4096 q97
                        let q99 := HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q96 + q98)
                        let q100 := HeckeWeil.Money.scale 204800000 q72
                        let q101 := HeckeWeil.Money.scale 204800000 (Real.log q76)
                        let q102 := q100 + q101
                        let q103 := q102 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                        let q104 := q99 + q103
                        have q105 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q92)
                        let q106 := q90 + HeckeWeil.Money.scale 184320000 q73
                        let q107 := q95 + (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1) + q106)
                        let q108 := HeckeWeil.Money.scale 204800000 q73
                        have q109 := HeckeWeil.Money.payScale 4096 5000 (q107 + q104) (q95 + (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000
                          (Real.log 1) + (q90 + q108)) + q104) q73 q105
                        have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 4096 q96 _ q98 q87 (@HeckeWeil.Money.payLeaf 4096 4096 q87))
                        have q111 := HeckeWeil.Money.payRight _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q110)
                        have q113 := HeckeWeil.Money.payLeaf 204800000 204795904 (Real.log 1)
                        have q114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q113
                        have q115 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q114)
                        let q116 := HeckeWeil.Money.scale 8192 q87 + q98
                        let q117 := HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q116
                        have q118 := HeckeWeil.Money.payLeft _ _ _ (q117 + q103) _ q115
                        have q120 := HeckeWeil.Money.payLeaf 0 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                        have q121 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q120
                        have q122 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q121)
                        let q123 := q95 + (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409595904 (Real.log 1) + q106)
                        let q124 := q102 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                        have q125 := HeckeWeil.Money.payScale 204800000 1 (q123 + (q117 + q124)) (q123 + (q117 + (q102 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q123 _ q122)
                        have q126 := HeckeWeil.Money.payLeaf 0 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                        have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q126
                        have q128 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q127)
                        have q129 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q125 (HeckeWeil.Money.payRight _ _ _ q123 _ q128)
                        have q130 := HeckeWeil.Money.payRight _ _ _ q123 _ (@HeckeWeil.Money.payLeft 204800000 q117 _ q124 _ (@HeckeWeil.Money.payLeft 204800000 _ _ q116 _ (@HeckeWeil.Money.payLeaf 204800000 204800000 _)))
                        have q133 := HeckeWeil.Money.payLeaf 9431616200000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q134 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204795904 (Real.log 1)) _ q133
                        have q135 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q134)
                        let q136 := HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q116
                        let q137 := q136 + q124
                        let q138 := HeckeWeil.Money.scale 9431616200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1) + q106
                        let q139 := q95 + q138
                        have q140 := HeckeWeil.Money.payScale 204800000 2 (q139 + q137) (q95 + (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1) + q106) + q137)
                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q137 _ q135)
                        have q141 := HeckeWeil.Money.payLeaf 204795904 204800000 (Real.log 1)
                        have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q141
                        have q143 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q142)
                        have q144 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q140 (HeckeWeil.Money.payLeft _ _ _ q137 _ q143)
                        have q145 := HeckeWeil.Money.payRight _ _ _ q139 _ (@HeckeWeil.Money.payRight 204800000 q124 _ q136 _ (@HeckeWeil.Money.payRight 204800000 _ _ q102 _ (@HeckeWeil.Money.payRight 204800000 _ _ _ _ q126)))
                        have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 4096 q96 _ q98 q87 (@HeckeWeil.Money.payLeaf 4096 4096 q87))
                        let q148 := q102 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                        let q149 := HeckeWeil.Money.scale 6537337081980 1 + (q93 + HeckeWeil.Money.scale 0 q76)
                        let q150 := q149 + q138
                        have q151 := HeckeWeil.Money.payRight _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q148 _ q147)
                        have q152 := HeckeWeil.Money.payRight _ _ _ q93 _ (HeckeWeil.Money.payLeaf 0 4096 q76)
                        have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6537337081980 1) _ q152
                        have q154 := HeckeWeil.Money.payLeft _ _ _ (q136 + q148) _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q153)
                        have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 4096 q98 _ q96 q97 (@HeckeWeil.Money.payLeaf 4096 4096 q97))
                        have q156 := HeckeWeil.Money.payRight _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q148 _ q155)
                        have q158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9431616200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1)) _
                          (@HeckeWeil.Money.payRight 184320000 _ _ q90 q73 (@HeckeWeil.Money.payLeaf 0 184320000 q73))
                        let q159 := q96 + HeckeWeil.Money.scale 8192 q97
                        let q160 := HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q159
                        let q161 := q160 + q148
                        have q162 := HeckeWeil.Money.payLeft _ _ _ q161 _ (HeckeWeil.Money.payRight _ _ _ q149 _ q158)
                        let q163 := HeckeWeil.Money.scale 0 q73
                        let q164 := q149 + (HeckeWeil.Money.scale 9431616200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1) + (q90 + q163))
                        let q165 := q164 + q161
                        have q166 := HeckeWeil.Money.payScale 20480000 9 q165 (q150 + q161) q73 q162
                        have q167 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeaf 204800000 204800000 q72)
                        have q168 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q167
                        have q169 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q168)
                        let q170 := HeckeWeil.Money.scale 409600000 q72 + q101
                        let q171 := q170 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                        let q172 := q160 + q171
                        have q173 := HeckeWeil.Money.payScale 20480000 10 q165 (q164 + q172) q72 q169
                        let q175 := HeckeWeil.Money.scale 0 q89
                        have q176 := HeckeWeil.Money.payRight _ _ _ (q149 + (HeckeWeil.Money.scale 9431616200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1) + (q175 + q163))) _
                          (@HeckeWeil.Money.payLeft 204800000 _ q160 q171 _ (@HeckeWeil.Money.payLeft 204800000 _ _ q159 _ (@HeckeWeil.Money.payLeaf 204800000 204800000 _)))
                        have q177 := HeckeWeil.Money.payLeft _ _ _ q163 _ (HeckeWeil.Money.payLeaf 0 204800000 q89)
                        have q178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9431616200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1)) _ q177
                        have q179 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payRight _ _ _ q149 _ q178)
                        have q180 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payLeaf 0 204800000 q73)
                        let q181 := q175 + q108
                        have q182 := HeckeWeil.Money.payRight 204800000 (q175 + q163) q181 (HeckeWeil.Money.scale 9431616200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1)) q73 q180
                        let q183 := HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q159
                        let q184 := q183 + q171
                        have q185 := HeckeWeil.Money.payLeft _ _ _ q184 _ (HeckeWeil.Money.payRight _ _ _ q149 _ q182)
                        have q191 := fun (q186 : 0 < q58) (q187 : 0 ≤ q4) => have q190 := (fun (q188 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 4999 q187 q188) q186 :); (HeckeWeil.Money.refuteLe _ _ q190 :)
                        have q197 := fun (q192 : 0 < q64) (q193 : 0 ≤ q2) => have q196 := (fun (q194 : q58 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q194 q193) q192 :); (HeckeWeil.Money.refuteLe _ _ q196 :)
                        have q202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q76) _ (HeckeWeil.Money.payLeaf 0 4096 q71)
                        have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6537337081980 1) _ q202
                        let q204 := HeckeWeil.Money.scale 9431616200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1) + q181
                        have q205 := HeckeWeil.Money.payLeft _ _ _ q184 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q203)
                        let q206 := HeckeWeil.Money.scale 0 q71
                        have q207 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payLeaf 0 4096 q76)
                        have q208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6537337081980 1) _ q207
                        have q209 := HeckeWeil.Money.payLeft _ _ _ q184 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q208)
                        let q210 := q206 + q94
                        have q211 := HeckeWeil.Money.payLeft _ _ _ q210 _ (HeckeWeil.Money.payLeaf 0 6537337081980 1)
                        have q212 := HeckeWeil.Money.payLeft _ _ _ q184 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q211)
                        let q213 := HeckeWeil.Money.scale 0 1 + q210
                        let q214 := q213 + q204 + q184
                        let q215 := HeckeWeil.Money.scale 6537337081980 1 + q210
                        have q216 := HeckeWeil.Money.payScale 943202580 6931 q214 (q215 + q204 + q184) 1 q212
                        have q217 := HeckeWeil.Money.payLeaf 9431616200000 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q218 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204795904 (Real.log 1)) _ q217
                        have q219 := HeckeWeil.Money.payRight _ _ _ q213 _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q218)
                        let q220 := q213 + (HeckeWeil.Money.scale 18863642000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1) + q181) + q184
                        have q221 := HeckeWeil.Money.payScale 943202580 10000 q214 q220 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q184 _ q219)
                        have q223 := HeckeWeil.Money.payLeaf 9432976850000 9430665150000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q224 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204795904 (Real.log 1)) _ q223
                        have q225 := HeckeWeil.Money.payRight _ _ _ q213 _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q224)
                        let q226 := HeckeWeil.Money.scale 9432976850000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1) + q181
                        let q227 := q213 + q226 + q184
                        have q228 := HeckeWeil.Money.payScale 943066515 10000 q227 q220 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q184 _ q225)
                        have q230 := HeckeWeil.Money.payLeaf 9432025800000 951050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                        have q231 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204795904 (Real.log 1)) _ q230
                        have q232 := HeckeWeil.Money.payRight _ _ _ q215 _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q231)
                        let q233 := q215 + (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204795904 (Real.log 1) + q181)
                        let q234 := q233 + q184
                        let q235 := q215 + q226 + q184
                        have q236 := HeckeWeil.Money.payScale 50000 19021 q234 q235 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q184 _ q232)
                        have q237 := HeckeWeil.Money.payRight _ _ _ q233 _ (@HeckeWeil.Money.payRight 204800000 q171 _ q183 _ (@HeckeWeil.Money.payRight 204800000 _ _ q170 _ (@HeckeWeil.Money.payLeft 204800000 _ _ _ _ q120)))
                        let q238 := q170 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                        have q239 := HeckeWeil.Money.payScale 50000 4096 q234 (q233 + (q183 + q238)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q237
                        have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 4096 q98 _ q96 q97 (@HeckeWeil.Money.payLeaf 4096 4096 q97))
                        have q242 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payLeft _ _ _ q238 _ q241)
                        have q243 := HeckeWeil.Money.payLeaf 204795904 4096 (Real.log 1)
                        have q244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q243
                        have q245 := HeckeWeil.Money.payRight _ _ _ q215 _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q244)
                        let q246 := q99 + q238
                        have q248 := HeckeWeil.Money.payLeft _ _ _ q94 _ (HeckeWeil.Money.payLeaf 0 4096 q71)
                        have q249 := HeckeWeil.Money.payRight 4096 q210 (q93 + q94) (HeckeWeil.Money.scale 6537337081980 1) q71 q248
                        let q250 := HeckeWeil.Money.scale 9432025800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1) + q181
                        have q251 := HeckeWeil.Money.payLeft _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q249)
                        have q254 := HeckeWeil.Money.payLeaf 204800000 204800000 (Real.log q76)
                        have q255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                          (HeckeWeil.Money.payRight _ _ _ q100 _ q254)
                        let q256 := q95 + q250
                        have q257 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q255)
                        have q259 := HeckeWeil.Money.payLeft _ _ _ q104 _ (@HeckeWeil.Money.payRight 204800000 q250 _ q95 q89 (@HeckeWeil.Money.payRight 204800000 q181 _ _ q89 (@HeckeWeil.Money.payLeft 204800000 q175 q90 q108 q89
                          (HeckeWeil.Money.payLeaf 0 204800000 q89))))
                        have q265 := fun (q70 : HeckeWeil.Money.scale 10 q72 = HeckeWeil.Money.scale 9 q73) (q74 : 0 ≤ q4) (q75 : q76 ≤ q3) (q77 : HeckeWeil.Money.scale 19021 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q78 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                          (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q79 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                          (HeckeWeil.Money.NormLemma.qp 3 0)) (q80 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q81 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q82 : Real.log 1 = 0) (q83 : q71 ≤ q76) (q84 : q64 < 1) (q85 : 0 ≤ q2) (q86 : q87 = HeckeWeil.Money.scale 5000 q73) =>
                          have q112 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q109 q111 (@HeckeWeil.Money.flipEq q87 _ q86) :); have q119 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 204795904 _) q118
                          (HeckeWeil.Money.flipEq _ _ q82) :); have q131 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q129 q130 (@HeckeWeil.Money.flipEq _ _ q79) :); have q132 := (HeckeWeil.Money.stepLL _ _ _ q112
                          (HeckeWeil.Money.stepLL _ _ _ q119 q131) :); have q146 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q145 (@HeckeWeil.Money.flipEq _ _ q78) :); have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q173
                          (@HeckeWeil.Money.flipEq _ _ q70) :); have q222 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q205 q209 q83) (HeckeWeil.Money.payLt _ _ _ _ _ _ q216 q221 q81) :);
                          have q229 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q228 (@HeckeWeil.Money.payScale 943066515 6932 q227 _ _ (@HeckeWeil.Money.payLeft 6537337081980 _ _ q184 _
                          (@HeckeWeil.Money.payLeft 6537337081980 q213 q215 q226 _ q211))) q80 :); have q240 := (HeckeWeil.Money.stepTL _ _ _ q229 (HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q239 q77) :); have q264 := (fun (q88 : 0 < q64) =>
                          have q157 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q151 q154) q156 (@HeckeWeil.Money.flipEq q97 _ (@HeckeWeil.Money.DB.mulLogP q58 q2 q88)) :);
                          have q198 := (HeckeWeil.Money.protectCut _ q191 (HeckeWeil.Money.protectCut _ q197 q88 q85) q74 :); have q199 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q198) :);
                          have q200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q176 q179) q185 q199 :); have q201 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q146 q157)
                          (HeckeWeil.Money.stepLL _ _ _ q174 q200) :); have q247 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q242 (HeckeWeil.Money.payLeft _ _ _ q246 _ q245) (HeckeWeil.Money.DB.logPosLt _ _ q88 q84) :);
                          have q252 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9) q198 :); have q253 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4096 _) q251 q252 :);
                          have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 204800000 q104 q246 _ q72 (@HeckeWeil.Money.payRight 204800000 q103 q238 q99 q72
                          (@HeckeWeil.Money.payLeft 204800000 q102 q170 _ q72 q167))) q257 (HeckeWeil.Money.DB.logPosLe _ _ q252 q83) :); have q260 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q257 q259 (@HeckeWeil.Money.Bridge.cmpLe _ q76 _
                          (@HeckeWeil.Money.Bridge.right q76) _ q3 q89 (@HeckeWeil.Money.Bridge.right q3) (@HeckeWeil.Money.stepTL _ q71 q76 q252 q83) q75) :); have q261 := (HeckeWeil.Money.stepTL _ _ _
                          (HeckeWeil.Money.stepTT _ _ _ q247 q253) (HeckeWeil.Money.stepLL _ _ _ q258 q260) :); have q262 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q222 q240) q261 :);
                          have q263 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q132 q201) q262 :); (HeckeWeil.Money.crash _ q263 :) :); (HeckeWeil.Money.refuteLt _ _ q264 :)
                        let q271 := HeckeWeil.Money.scale 100 q76 + HeckeWeil.Money.scale 100 (Real.log 1)
                        let q272 := q6 + q271
                        have q273 := HeckeWeil.Money.payScale 1 100 q272 (q13 + q271) q3 (@HeckeWeil.Money.payLeft 100 q6 q13 _ q3 (@HeckeWeil.Money.payLeft 100 _ q12 q5 q3 (HeckeWeil.Money.payLeaf 0 100 q3)))
                        have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3) _ (HeckeWeil.Money.payLeaf 1 1 q4)
                        have q275 := HeckeWeil.Money.payScale 1 1 q272 (q16 + q271) q4 (HeckeWeil.Money.payLeft _ _ _ q271 _ q274)
                        have q283 := fun (q266 : q5 = q12) (q267 : Real.log 1 = 0) (q268 : Real.log 1 ≤ q76) (q269 : q76 ≤ q3) => have q276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q273 q275 (HeckeWeil.Money.flipEq _ _ q266) :);
                          have q277 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 q271 _ q16 _ (@HeckeWeil.Money.payRight 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 100 100 _)))
                          (HeckeWeil.Money.flipEq _ _ q267) :); have q278 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 q271 _ q16 _ (@HeckeWeil.Money.payRight 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 100 100 _)))
                          (@HeckeWeil.Money.payRight 100 q271 _ q16 q76 (@HeckeWeil.Money.payLeft 100 _ _ _ q76 (@HeckeWeil.Money.payLeaf 100 100 q76))) q268 :); have q279 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                          (@HeckeWeil.Money.payRight 100 q271 _ q16 q76 (@HeckeWeil.Money.payLeft 100 _ _ _ q76 (@HeckeWeil.Money.payLeaf 100 100 q76))) (HeckeWeil.Money.payLeft _ _ _ q271 _ q32) q269 :); have q282 := (fun
                          (q270 : q4 < 0) => have q280 := (HeckeWeil.Money.stepLT _ _ _ q279 (@HeckeWeil.Money.payLt 0 _ _ _ q4 _ (@HeckeWeil.Money.payLeft 1 q13 q33 q271 q4 q56) (@HeckeWeil.Money.payZero 1 _) q270) :);
                          have q281 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q276 q277) (HeckeWeil.Money.stepLT _ _ _ q278 q280) :); (HeckeWeil.Money.crash _ q281 :) :); (HeckeWeil.Money.refuteLt _ _ q282 :)
                        have q284 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q2)
                        have q285 := HeckeWeil.Money.Translate.yes _ _ q284 (And.right (@And.right _ _ (@R_bounds u)))
                        have q286 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q285
                        have q287 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q285
                        have q288 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q25
                        have q289 := HeckeWeil.Money.Translate.yes _ _ q288 (And.left (@And.right _ _ (@R_bounds u)))
                        have q290 := HeckeWeil.Money.protectCut _ q283 (HeckeWeil.Money.DB.mulScale 99 0 q3) Real.log_one q286 (HeckeWeil.Money.DB.logPosLe _ _ q287 q289)
                        have q291 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                        have q292 := (by norm_num : (@Eq ℝ (Nat.cast 9 / 10 ^ 1) (Nat.cast 9 * (10 ^ 1)⁻¹) :))
                        have q293 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                        have q294 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                        have q295 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                        have q296 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q294 q295
                        have q297 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q293 q296)
                        have q298 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q297) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                        have q299 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q298
                        have q300 := HeckeWeil.Money.NormLemma.tr _ _ _ q299 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
                        have q301 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q292 q300)
                        have q302 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                          (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q301
                        have q303 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.9) _ _ _ q302 (HeckeWeil.Money.NormLemma.rr q76)
                        have q304 := HeckeWeil.Money.Translate.yes _ _ q303 (@And.left _ _ (@R_bounds u))
                        have q305 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                          (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
                        have q306 := HeckeWeil.Money.NormLemma.tr _ _ _ q305 (HeckeWeil.Money.NormLemma.rpnat q4 4999)
                        have q307 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q306
                        have q308 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q307
                        have q309 := HeckeWeil.Money.NormLemma.tr _ _ _ q308 (HeckeWeil.Money.NormLemma.ticomm q2 q58)
                        have q310 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q309
                        have q312 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                        have q318 := fun (q1 : (¬1 ≤ q2 * L u ^ 5000 :)) => have q311 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q310 q1) :); have q313 := (HeckeWeil.Money.protectCut _ q265
                          (HeckeWeil.Money.DB.rpQ _ 8 9 q290) q290 (HeckeWeil.Money.DB.logPosLe _ _ q287 q289) q291 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                          (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q304 q311 q312 (HeckeWeil.Money.DB.powLog q4 5000) :);
                          have q314 := (HeckeWeil.Money.protectCut _ q62 (HeckeWeil.Money.protectCut _ q69 q313 q287) :); have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q56)
                          (@HeckeWeil.Money.payZero 1 _) q314 :); have q316 := (HeckeWeil.Money.stepLT _ _ _ q35 (HeckeWeil.Money.stepTL _ _ _ q55 q315) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q23 q316) :)
                        exact Classical.byContradiction q318))

lemma seedGrid_dyadicV : ∃ k : ℕ, seedGridV u = 2^k := (upDySpec _).2.1

instance : NeZero (seedGridV u) := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                        let q3 := Real.log (Nat.cast (Param.r u.base))
                                        let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                        let q5 := HeckeWeil.Money.scale 1 q4
                                        let q6 := HeckeWeil.Money.scale 100 q3
                                        let q8 : ℝ := Nat.cast u.base.t
                                        let q9 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
                                        let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q8
                                        let q14 := HeckeWeil.Money.scale 100 q9
                                        let q15 := HeckeWeil.Money.scale 100 q10 + q14
                                        let q16 := HeckeWeil.Money.scale 0 q3 + q5 + q15
                                        let q17 := q6 + q5 + q15
                                        have q18 := HeckeWeil.Money.payScale 1 100 q16 q17 q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 _ q6 q5 q3 (@HeckeWeil.Money.payLeaf 0 100 q3)))
                                        let q19 := HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4
                                        have q20 := HeckeWeil.Money.payScale 1 1 q16 (q19 + q15) q4 (@HeckeWeil.Money.payLeft 1 _ _ q15 q4 (@HeckeWeil.Money.payRight 1 q5 _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                                        have q22 := HeckeWeil.Money.payLeft _ _ _ q14 _ (HeckeWeil.Money.payLeaf 0 100 q10)
                                        have q23 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q10) _ (HeckeWeil.Money.payLeaf 100 100 q9)
                                        have q26 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                        have q31 := fun (q2 : q5 = q6) (q7 : q9 = q10) (q11 : q9 ≤ q3) (q12 : 0 < q10) => have q21 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q18 q20 (HeckeWeil.Money.flipEq _ _ q2) :);
                                          have q24 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q19 _ q22) (HeckeWeil.Money.payRight _ _ _ q19 _ q23) (HeckeWeil.Money.flipEq _ _ q7) :);
                                          have q25 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q19 _ q23) (@HeckeWeil.Money.payLeft 100 q19 _ _ q3 (@HeckeWeil.Money.payLeft 100 _ q6 _ q3
                                          (@HeckeWeil.Money.payLeaf 0 100 q3))) q11 :); have q30 := (fun (q13 : q4 ≤ 0) => have q27 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q26)
                                          (HeckeWeil.Money.payZero 1 q17) q13 :); have q28 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q10 (@HeckeWeil.Money.payZero 100 _)
                                          (@HeckeWeil.Money.payRight 100 _ q15 _ q10 q22) q12) q27 :); have q29 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q21 q24) (HeckeWeil.Money.stepLT _ _ _ q25 q28) :);
                                          (HeckeWeil.Money.crash _ q29 :) :); (HeckeWeil.Money.refuteLe _ _ q30 :)
                                        have q32 := HeckeWeil.Money.NormLemma.ticomm q8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q33 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                        have q34 := HeckeWeil.Money.DB.rpPos _ q8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                        have q35 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                        have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                          (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q8)))
                                        have q37 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q35 q36) (Param.r_eq u.base)
                                        have q38 := HeckeWeil.Money.DB.logPosLe _ _ q34 (HeckeWeil.Money.flipEq _ _ q37)
                                        have q47 := fun (q39 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q40 : HeckeWeil.Money.scale 10000 (Real.log
                                          (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q42 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                          (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                          (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q39 :); have q43 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                          (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q40 :);
                                          have q46 := (fun (q41 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q44 := (HeckeWeil.Money.stepTL _ _ _ q43 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                          (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q41) :); (HeckeWeil.Money.crash _
                                          (HeckeWeil.Money.stepTT _ _ _ q42 q44) :) :); (HeckeWeil.Money.refuteLe _ _ q46 :)
                                        have q48 := HeckeWeil.Money.protectCut _ q47 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                        have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                        have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                          (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                        have q51 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q50
                                        have q52 := HeckeWeil.Money.NormLemma.tr _ _ _ q51 (@HeckeWeil.Money.NormLemma.ti1' _)
                                        have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q52
                                        have q54 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q53) (HeckeWeil.Money.NormLemma.rr q8)
                                        have q55 := HeckeWeil.Money.Translate.yes _ _ q54 (Param.t_big u.base)
                                        have q56 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q55
                                        have q57 := HeckeWeil.Money.protectCut _ q31 (HeckeWeil.Money.DB.mulScale 99 0 q3) (HeckeWeil.Money.DB.rpLog _ _ _ q32 q33) q38 (HeckeWeil.Money.DB.mulPP _ _ q48 q56)
                                        have q58 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u)))
                                        have q59 := HeckeWeil.Money.Translate.yes _ _ q58 (And.right (@And.right _ _ (@R_bounds u)))
                                        have q60 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q59
                                        have q61 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 5000 q57) q60
                                        have q62 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                          (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
                                        have q63 := HeckeWeil.Money.NormLemma.tr _ _ _ q62 (HeckeWeil.Money.NormLemma.rpnat q4 4999)
                                        have q64 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q63
                                        have q65 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u))) q64
                                        have q66 := HeckeWeil.Money.NormLemma.tr _ _ _ q65 (@HeckeWeil.Money.NormLemma.ticomm _ _)
                                        have q67 := HeckeWeil.Money.NormLemma.rr (Nat.cast (seedGridV u))
                                        have q68 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q66 q67) (@And.left _ _ (@seedGrid_boundsV u))
                                        have q69 := HeckeWeil.Money.Translate.n_eq _ _ _ _ q67 HeckeWeil.Money.Translate.nzero
                                        have q72 := fun (q1 : ¬seedGridV u ≠ 0) => have q70 := (HeckeWeil.Money.Translate.yes _ _ q69 (HeckeWeil.Money.Translate.nnpos _ q1) :);
                                          (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.stepTL _ _ _ q61 q68) (HeckeWeil.Money.weakenEq _ _ q70) :)
                                        exact Classical.byContradiction q72)⟩

private lemma dyadic_dvd {m n : ℕ} (hm : ∃ k : ℕ, m = 2^k) (hn : ∃ k : ℕ, n = 2^k)
    (h : m ≤ n) : m ∣ n := by
  obtain ⟨_,rfl⟩ := hm; obtain ⟨_,rfl⟩ := hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h)

lemma seedGrid_dvdV : seedGridV u ∣ u.D :=
  dyadic_dvd (seedGrid_dyadicV u) ⟨_,u.D_dyadic⟩ (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : ℝ := Nat.cast (Param.r u.base)
                                                      let q3 := Real.log q2
                                                      let q4 := HeckeWeil.Money.scale 0 q3
                                                      let q5 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                      let q6 := HeckeWeil.Money.scale 1 q5
                                                      let q7 := HeckeWeil.Money.scale 2 q5
                                                      let q8 := q7 + HeckeWeil.Money.scale 100 (Real.log 1)
                                                      let q9 := q4 + q8
                                                      have q10 := HeckeWeil.Money.payScale 1 1 (q4 + (q6 + HeckeWeil.Money.scale 100 (Real.log 1))) q9 q5 (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                      have q11 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                      have q12 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 100 _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _))) q10 q11
                                                      have q13 := HeckeWeil.Money.payRight _ _ _ q7 _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))
                                                      let q14 := q7 + HeckeWeil.Money.scale 200 (Real.log 1)
                                                      have q15 := HeckeWeil.Money.payRight 100 q8 q14 q4 (Real.log 1) q13
                                                      have q16 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 q9) q15 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                      let q18 := HeckeWeil.Money.scale 100 q3
                                                      let q19 := Real.log (q2 ^ 100)
                                                      let q20 := Real.log (P u)
                                                      let q23 := P u ^ 200000000
                                                      let q24 := Real.log q23
                                                      let q25 := q5 ^ 5000
                                                      let q26 : ℝ := Nat.cast (R u)
                                                      let q27 := q25 * q26
                                                      let q28 := HeckeWeil.Money.NormLemma.qp 1 0 * q27
                                                      let q29 := Real.log q28
                                                      let q33 := Real.log q26
                                                      let q35 := Real.log q27
                                                      let q36 := Real.log q25
                                                      let q42 := q5 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
                                                      let q46 := Real.log q5
                                                      have q49 := HeckeWeil.Money.payLeaf 0 45715340400754530752573 q5
                                                      let q50 := HeckeWeil.Money.scale 228582416582700 q33
                                                      let q51 := HeckeWeil.Money.scale 4571534040304035491840000 q3
                                                      let q52 := HeckeWeil.Money.scale 1142913499645081600 1 + q51
                                                      have q53 := HeckeWeil.Money.payRight _ _ _ q52 _ (HeckeWeil.Money.payLeft _ _ _ q50 _ q49)
                                                      let q54 := HeckeWeil.Money.scale 45716483316540000000000 q20 + HeckeWeil.Money.scale 17006620486958489600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      let q55 := HeckeWeil.Money.scale 2559645081245081600 (Real.log q3)
                                                      let q56 := HeckeWeil.Money.scale 2559645081245081600 q46
                                                      let q57 := q55 + q56
                                                      let q58 := q54 + q57
                                                      let q59 := HeckeWeil.Money.scale 228582416582700 q36
                                                      let q60 := HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q59
                                                      let q61 := HeckeWeil.Money.scale 228582416582700 q35
                                                      let q62 := q61 + HeckeWeil.Money.scale 228582416582700 q29
                                                      let q63 := q60 + q62
                                                      let q64 := HeckeWeil.Money.scale 45715340403040354918400 q19
                                                      let q65 := HeckeWeil.Money.scale 228582416582700 q24 + q64
                                                      let q66 := Real.log q20
                                                      let q67 := HeckeWeil.Money.scale 2559645081245081600 q66
                                                      let q68 := Real.log q42
                                                      let q69 := HeckeWeil.Money.scale 1416731581600000000 q68
                                                      let q70 := q69 + HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                      let q71 := q67 + q70
                                                      let q72 := q65 + q71
                                                      let q73 := q63 + q72
                                                      have q74 := HeckeWeil.Money.payLeft _ _ _ q73 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q53)
                                                      let q75 := HeckeWeil.Money.scale 0 q5
                                                      let q76 := q75 + q50
                                                      let q77 := q52 + q76
                                                      let q78 := q77 + q58 + q73
                                                      let q79 := HeckeWeil.Money.scale 45715340400754530752573 q5 + q50
                                                      let q80 := q52 + q79
                                                      let q81 := q80 + q58 + q73
                                                      have q82 := HeckeWeil.Money.payScale 45715340400754530752573 1 q78 q81 q5 q74
                                                      have q83 := HeckeWeil.Money.payLeft _ _ _ q58 _ (@HeckeWeil.Money.payLeft 4571534040075453075257300 q52 _ q76 q3 (@HeckeWeil.Money.payRight 4571534040075453075257300 q51 _ _ q3
                                                        (@HeckeWeil.Money.payLeaf 4571534040304035491840000 4571534040075453075257300 q3)))
                                                      let q84 := HeckeWeil.Money.scale 1142913499645081600 1 + HeckeWeil.Money.scale 9143068080379488567097300 q3 + q76
                                                      let q85 := q84 + q58
                                                      have q86 := HeckeWeil.Money.payScale 45715340400754530752573 100 q78 (q85 + q73) q3 (HeckeWeil.Money.payLeft _ _ _ q73 _ q83)
                                                      have q88 := HeckeWeil.Money.payLeft _ _ _ q72 _ (@HeckeWeil.Money.payLeft 228582416582700 _ q60 q62 q36 (@HeckeWeil.Money.payRight 228582416582700 _ q59 _ q36
                                                        (@HeckeWeil.Money.payLeaf 0 228582416582700 q36)))
                                                      have q89 := HeckeWeil.Money.payRight _ _ _ q84 _ (@HeckeWeil.Money.payRight 1142912082913500000 q57 _ q54 q46 (@HeckeWeil.Money.payRight 1142912082913500000 q56 _ q55 q46
                                                        (@HeckeWeil.Money.payLeaf 2559645081245081600 1142912082913500000 q46)))
                                                      let q90 := HeckeWeil.Money.scale 0 q36
                                                      let q91 := HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q90 + q62
                                                      let q92 := q91 + q72
                                                      let q93 := q55 + HeckeWeil.Money.scale 3702557164158581600 q46
                                                      let q94 := q84 + (q54 + q93) + q92
                                                      have q95 := HeckeWeil.Money.payScale 228582416582700 5000 (q85 + q92) q94 q46 (HeckeWeil.Money.payLeft _ _ _ q92 _ q89)
                                                      have q97 := HeckeWeil.Money.payRight _ _ _ q84 _ (@HeckeWeil.Money.payLeft 45716483316540000000000 _ q54 q93 q20 (@HeckeWeil.Money.payLeft 45716483316540000000000 _ _ _ q20
                                                        (@HeckeWeil.Money.payLeaf 0 45716483316540000000000 q20)))
                                                      let q98 := HeckeWeil.Money.scale 0 q20
                                                      let q99 := q98 + HeckeWeil.Money.scale 17006620486958489600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q93
                                                      let q100 := q84 + q99
                                                      have q101 := HeckeWeil.Money.payScale 228582416582700 200000000 (q100 + q92) q94 q20 (HeckeWeil.Money.payLeft _ _ _ q92 _ q97)
                                                      have q102 := HeckeWeil.Money.payRight _ _ _ q91 _ (@HeckeWeil.Money.payLeft 228582416582700 q65 _ q71 q24 (@HeckeWeil.Money.payLeft 228582416582700 _ _ q64 q24
                                                        (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q24)))
                                                      have q104 := HeckeWeil.Money.payLeaf 4571534040075453075257300 4571534040304035491840000 q3
                                                      have q105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1142913499645081600 1) _ q104
                                                      have q106 := HeckeWeil.Money.payLeft _ _ _ q99 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q105)
                                                      let q107 := HeckeWeil.Money.scale 457164833165400 q24
                                                      let q108 := q107 + q64
                                                      let q109 := q91 + (q108 + q71)
                                                      let q110 := HeckeWeil.Money.scale 1142913499645081600 1 + HeckeWeil.Money.scale 4571534040075453075257300 q3
                                                      let q111 := q110 + q76
                                                      let q112 := q111 + q99
                                                      have q113 := HeckeWeil.Money.payScale 45715340403040354918400 100 (q112 + q109) (q100 + q109) q3 (HeckeWeil.Money.payLeft _ _ _ q109 _ q106)
                                                      have q114 := HeckeWeil.Money.payRight _ _ _ q91 _ (@HeckeWeil.Money.payLeft 45715340403040354918400 q108 _ q71 q19 (@HeckeWeil.Money.payRight 45715340403040354918400 q64 _ q107 q19
                                                        (@HeckeWeil.Money.payLeaf 45715340403040354918400 45715340403040354918400 q19)))
                                                      have q117 := HeckeWeil.Money.payLeaf 0 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                      have q118 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q117)
                                                      let q119 := q107 + HeckeWeil.Money.scale 91430680806080709836800 q19
                                                      let q120 := q119 + q71
                                                      have q121 := HeckeWeil.Money.payRight _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q118)
                                                      have q122 := HeckeWeil.Money.payLeaf 17006620486958489600 5119290162490163200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q123 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q122)
                                                      let q124 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q90
                                                      let q125 := q124 + q62
                                                      let q126 := q125 + q120
                                                      have q127 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q123)
                                                      let q128 := q111 + (q98 + HeckeWeil.Money.scale 22125910649448652800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q93)
                                                      have q129 := HeckeWeil.Money.payScale 2559645081245081600 2 (q112 + q126) (q128 + q126) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q127
                                                      have q130 := HeckeWeil.Money.payRight _ _ _ q119 _ (@HeckeWeil.Money.payRight 2559645081245081600 q70 _ q67 _ (@HeckeWeil.Money.payRight 2559645081245081600 _ _ q69 _
                                                        (@HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 _)))
                                                      have q131 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payRight _ _ _ q125 _ q130)
                                                      let q133 := q119 + (q67 + (q69 + HeckeWeil.Money.scale 5119290162490163200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                      have q134 := HeckeWeil.Money.payLeft _ _ _ q133 _ (@HeckeWeil.Money.payRight 228582416582700 _ q62 q124 q29 (@HeckeWeil.Money.payRight 228582416582700 _ _ q61 q29
                                                        (@HeckeWeil.Money.payLeaf 0 228582416582700 q29)))
                                                      have q135 := HeckeWeil.Money.payLeaf 22125910649448652800 228582416582700 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q136 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q135)
                                                      let q137 := q61 + HeckeWeil.Money.scale 0 q29
                                                      have q138 := HeckeWeil.Money.payLeft _ _ _ (q124 + q137 + q133) _ (HeckeWeil.Money.payRight _ _ _ q111 _ q136)
                                                      have q139 := HeckeWeil.Money.payLeft _ _ _ q133 _ (@HeckeWeil.Money.payRight 228582416582700 q137 _ q124 q35 (@HeckeWeil.Money.payLeft 228582416582700 q61 _ _ q35
                                                        (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q35)))
                                                      let q140 := q98 + HeckeWeil.Money.scale 22126139231865235500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      let q141 := q140 + q93
                                                      let q142 := q111 + q141
                                                      have q143 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q138 (HeckeWeil.Money.payRight _ _ _ q142 _ q139)
                                                      have q145 := HeckeWeil.Money.payLeft _ _ _ q133 _ (@HeckeWeil.Money.payLeft 228582416582700 q124 _ q137 q36 (@HeckeWeil.Money.payRight 228582416582700 q90 q59 _ q36
                                                        (@HeckeWeil.Money.payLeaf 0 228582416582700 q36)))
                                                      have q146 := HeckeWeil.Money.payLeft _ _ _ q141 _ (@HeckeWeil.Money.payRight 228582416582700 q76 _ q110 q33 (@HeckeWeil.Money.payRight 228582416582700 q50 _ q75 q33
                                                        (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q33)))
                                                      let q147 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q59 + q137
                                                      let q148 := q147 + q133
                                                      have q149 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q142 _ q145) (HeckeWeil.Money.payLeft _ _ _ q148 _ q146)
                                                      have q151 := HeckeWeil.Money.payLeaf 0 1416731581600000000 q68
                                                      have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5119290162490163200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q151
                                                      have q153 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q67 _ q152)
                                                      let q154 := q110 + (q75 + HeckeWeil.Money.scale 457164833165400 q33)
                                                      let q155 := q154 + q141
                                                      have q156 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q147 _ q153)
                                                      let q157 := HeckeWeil.Money.scale 0 q68
                                                      let q158 := q119 + (q67 + (q157 + HeckeWeil.Money.scale 5119290162490163200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                      let q159 := q147 + q158
                                                      let q160 := q155 + q159
                                                      have q161 := HeckeWeil.Money.payScale 1416731581600 1000000 q160 (q155 + q148) q68 q156
                                                      have q162 := HeckeWeil.Money.payRight _ _ _ q154 _ (@HeckeWeil.Money.payRight 1416732998331581600 q93 _ q140 q46 (@HeckeWeil.Money.payRight 1416732998331581600 _ _ q55 q46
                                                        (@HeckeWeil.Money.payLeaf 3702557164158581600 1416732998331581600 q46)))
                                                      have q163 := HeckeWeil.Money.payScale 1416731581600 1000001 q160 (q154 + (q140 + (q55 + HeckeWeil.Money.scale 5119290162490163200 q46)) + q159) q46
                                                        (HeckeWeil.Money.payLeft _ _ _ q159 _ q162)
                                                      have q165 := HeckeWeil.Money.payRight _ _ _ q154 _ (@HeckeWeil.Money.payRight 2559645081245081600 q57 _ q140 q46 (@HeckeWeil.Money.payRight 2559645081245081600 q56 _ q55 q46
                                                        (@HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 q46)))
                                                      have q166 := HeckeWeil.Money.payRight _ _ _ (q154 + (q140 + q57)) _ (@HeckeWeil.Money.payLeft 2559645081245081600 q147 _ q158 _ (@HeckeWeil.Money.payLeft 2559645081245081600 _ q60 q137 _
                                                        (@HeckeWeil.Money.payLeft 2559645081245081600 _ _ q59 _ q117)))
                                                      have q167 := HeckeWeil.Money.payRight _ _ _ q154 _ (@HeckeWeil.Money.payRight 2559645081245081600 q57 _ q140 _ (@HeckeWeil.Money.payLeft 2559645081245081600 q55 _ q56 _
                                                        (@HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 _)))
                                                      let q168 := q60 + q137
                                                      let q169 := q168 + q158
                                                      have q170 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q166 (HeckeWeil.Money.payLeft _ _ _ q169 _ q167)
                                                      have q176 := fun (q171 : 0 < q25) (q172 : 0 ≤ q5) => have q175 := (fun (q173 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 4999 q172 q173) q171 :);
                                                        (HeckeWeil.Money.refuteLe _ _ q175 :)
                                                      have q181 := HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                      have q182 := HeckeWeil.Money.payRight _ _ _ q67 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q181)
                                                      have q183 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q182)
                                                      let q184 := HeckeWeil.Money.scale 5119290162490163200 (Real.log q3) + q56
                                                      let q185 := q154 + (q140 + q184)
                                                      let q186 := q67 + (q157 + HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                      let q187 := q168 + (q119 + q186)
                                                      let q188 := q185 + q187
                                                      have q189 := HeckeWeil.Money.payScale 624913349913350 4096 q188 (q185 + q169) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q185 _ q183)
                                                      have q190 := HeckeWeil.Money.payRight _ _ _ q154 _ (@HeckeWeil.Money.payLeft 11887101742051743700 q140 _ q184 _ (@HeckeWeil.Money.payRight 11887101742051743700 _ _ q98 _
                                                        (@HeckeWeil.Money.payLeaf 22126139231865235500 11887101742051743700 _)))
                                                      let q191 := q98 + HeckeWeil.Money.scale 34013240973916979200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q184
                                                      have q192 := HeckeWeil.Money.payScale 624913349913350 19022 q188 (q154 + q191 + q187) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q187 _ q190)
                                                      have q193 := HeckeWeil.Money.payLeft _ _ _ q191 _ (@HeckeWeil.Money.payRight 228582416582700 q76 _ q110 q33 (@HeckeWeil.Money.payRight 228582416582700 q50 _ q75 q33
                                                        (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q33)))
                                                      have q194 := HeckeWeil.Money.payLeaf 4571534040075453075257300 228582416582700 q3
                                                      have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1142913499645081600 1) _ q194
                                                      have q196 := HeckeWeil.Money.payLeft _ _ _ q191 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q195)
                                                      have q199 := HeckeWeil.Money.payLeaf 45715340403040354918400 45715340403040354918400 q19
                                                      have q200 := HeckeWeil.Money.payLeft _ _ _ q186 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q199)
                                                      have q201 := HeckeWeil.Money.payRight _ _ _ (q77 + q191) _ (HeckeWeil.Money.payRight _ _ _ q168 _ q200)
                                                      have q202 := HeckeWeil.Money.payLeaf 0 45715340403040354918400 q20
                                                      have q203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34013240973916979200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q202
                                                      have q204 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q203)
                                                      let q205 := q168 + (q108 + q186)
                                                      have q208 := HeckeWeil.Money.payRight _ _ _ q168 _ (@HeckeWeil.Money.payRight 1416731581600000000 _ q186 q108 q66 (@HeckeWeil.Money.payLeft 1416731581600000000 _ q67 _ q66
                                                        (@HeckeWeil.Money.payLeaf 1142913499645081600 1416731581600000000 q66)))
                                                      let q209 := HeckeWeil.Money.scale 45715340403040354918400 q20
                                                      let q210 := q209 + HeckeWeil.Money.scale 34013240973916979200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      let q211 := q210 + q184
                                                      let q212 := q80 + q211
                                                      have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q151
                                                      have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1142913499645081600 q66) _ q213
                                                      have q215 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q214)
                                                      have q220 := fun (q216 : 0 < q5) => have q219 := (fun (q217 : q3 ≤ 0) => have q218 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q3) q217 :);
                                                        (HeckeWeil.Money.absurdLe _ _ q218 q216 :) :); (HeckeWeil.Money.refuteLe _ _ q219 :)
                                                      have q225 := HeckeWeil.Money.payRight _ _ _ q80 _ (@HeckeWeil.Money.payLeft 15357870487470489600 _ q210 q57 _ (@HeckeWeil.Money.payRight 15357870487470489600 _ _ q209 _
                                                        (@HeckeWeil.Money.payLeaf 18655370486446489600 15357870487470489600 _)))
                                                      let q226 := q168 + (q108 + (HeckeWeil.Money.scale 1142913499645081600 q66 + q70))
                                                      let q227 := q209 + HeckeWeil.Money.scale 18655370486446489600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q57
                                                      let q228 := q80 + q227
                                                      have q229 := HeckeWeil.Money.payScale 2559645081245081600 6 (q228 + q226) (q80 + (q210 + q57) + q226) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        (HeckeWeil.Money.payLeft _ _ _ q226 _ q225)
                                                      have q230 := HeckeWeil.Money.payRight _ _ _ q210 _ (@HeckeWeil.Money.payLeft 2559645081245081600 q55 _ q56 _ (@HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 _))
                                                      have q231 := HeckeWeil.Money.payLeft _ _ _ q226 _ (HeckeWeil.Money.payRight _ _ _ q80 _ q230)
                                                      have q232 := HeckeWeil.Money.payRight _ _ _ q168 _ (@HeckeWeil.Money.payRight 2559645081245081600 _ _ q108 q66 (@HeckeWeil.Money.payLeft 2559645081245081600 _ _ q70 q66
                                                        (@HeckeWeil.Money.payLeaf 1142913499645081600 2559645081245081600 q66)))
                                                      let q236 := HeckeWeil.Money.scale 3702558580890163200 q66 + q70
                                                      have q237 := HeckeWeil.Money.payLeft _ _ _ q236 _ (@HeckeWeil.Money.payLeft 228582416582700 _ q107 q64 q24 (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q24))
                                                      have q238 := HeckeWeil.Money.payRight _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q237)
                                                      have q239 := HeckeWeil.Money.payRight _ _ _ q60 _ (@HeckeWeil.Money.payRight 228582416582700 _ _ q61 q29 (@HeckeWeil.Money.payLeaf 0 228582416582700 q29))
                                                      let q240 := q65 + q236
                                                      have q241 := HeckeWeil.Money.payRight _ _ _ q228 _ (HeckeWeil.Money.payLeft _ _ _ q240 _ q239)
                                                      have q242 := HeckeWeil.Money.payRight _ _ _ q65 _ (@HeckeWeil.Money.payLeft 1142913499645081600 q67 _ q70 q66 (@HeckeWeil.Money.payLeaf 2559645081245081600 1142913499645081600 q66))
                                                      let q243 := HeckeWeil.Money.scale 0 1 + q51 + q79
                                                      let q244 := q243 + q227
                                                      have q245 := HeckeWeil.Money.payRight _ _ _ q244 _ (HeckeWeil.Money.payRight _ _ _ q63 _ q242)
                                                      have q246 := HeckeWeil.Money.payLeft _ _ _ q227 _ (@HeckeWeil.Money.payLeft 1142913499645081600 _ q52 q79 _ (@HeckeWeil.Money.payLeft 1142913499645081600 _ _ q51 _
                                                        (@HeckeWeil.Money.payLeaf 0 1142913499645081600 _)))
                                                      let q247 := q63 + q240
                                                      have q248 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q245 (HeckeWeil.Money.payLeft _ _ _ q247 _ q246)
                                                      have q249 := HeckeWeil.Money.payLeaf 18655370486446489600 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q250 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q209 _ q249)
                                                      have q251 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payRight _ _ _ q80 _ q250)
                                                      let q252 := q228 + q247
                                                      have q253 := HeckeWeil.Money.payScale 1142913499645081600 0 q252 q252 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q251
                                                      have q254 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q248 (HeckeWeil.Money.payNeg _ _ _ _ q253)
                                                      have q255 := HeckeWeil.Money.payScale 1142913499645081600 1 (q244 + q73) q252 (q66 + 1 + -HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q254
                                                      have q256 := HeckeWeil.Money.payLeaf 45715340403040354918400 1142913499645081600 q20
                                                      have q257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18655370486446489600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q256
                                                      have q258 := HeckeWeil.Money.payRight _ _ _ q243 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q257)
                                                      have q261 := HeckeWeil.Money.payRight _ _ _ q243 _ (@HeckeWeil.Money.payLeft 1648749999488000000 q54 _ q57 _ (@HeckeWeil.Money.payRight 1648749999488000000 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 17006620486958489600 1648749999488000000 _)))
                                                      let q262 := q243 + q58 + q73
                                                      have q263 := HeckeWeil.Money.payScale 164874999948800 10000 q262 (q243 + (HeckeWeil.Money.scale 45716483316540000000000 q20 + HeckeWeil.Money.scale 18655370486446489600 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) + q57) + q73) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q73 _ q261)
                                                      have q264 := HeckeWeil.Money.payLeft _ _ _ q58 _ (@HeckeWeil.Money.payLeft 1142913499645081600 _ q52 q79 _ (@HeckeWeil.Money.payLeft 1142913499645081600 _ _ q51 _
                                                        (@HeckeWeil.Money.payLeaf 0 1142913499645081600 _)))
                                                      have q265 := HeckeWeil.Money.payScale 164874999948800 6932 q262 q81 1 (HeckeWeil.Money.payLeft _ _ _ q73 _ q264)
                                                      have q272 := fun (q17 : q6 = q18 → q19 = q18 → q19 ≤ q20 → 0 < q5 → HeckeWeil.Money.scale 32 q3 ≤ q20)
                                                        (q21 : q6 = q18 → q19 = q18 → q19 ≤ q20 → 0 < q5 → HeckeWeil.Money.scale 64 q3 < q20) (q22 : q24 < q29) (q30 : q19 ≤ q20) (q31 : 0 < q25) (q32 : q33 ≤ q3) (q34 : q35 = q36 + q33)
                                                        (q37 : q29 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q35) (q38 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) (q39 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) (q40 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q41 : q20 ≤ q42)
                                                        (q43 : q19 = q18) (q44 : q24 = HeckeWeil.Money.scale 200000000 q20) (q45 : q36 = HeckeWeil.Money.scale 5000 q46) (q47 : q6 = q18) =>
                                                        have q87 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q82 q86 (HeckeWeil.Money.weakenEq _ _ q47) :); have q96 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (HeckeWeil.Money.payRight _ _ _ q85 _ q88) q95 (@HeckeWeil.Money.weakenEq q36 _ q45) :); have q103 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q101
                                                        (HeckeWeil.Money.payRight _ _ _ q100 _ q102) (HeckeWeil.Money.flipEq _ _ q44) :); have q115 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q113 (HeckeWeil.Money.payRight _ _ _ q112 _ q114)
                                                        (HeckeWeil.Money.flipEq _ _ q43) :); have q116 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q87 q96) (HeckeWeil.Money.stepLL _ _ _ q103 q115) :);
                                                        have q132 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q121 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q129 q131) (@HeckeWeil.Money.weakenEq _ _ q39) :);
                                                        have q144 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q128 _ q134) q143 (@HeckeWeil.Money.weakenEq q29 _ q37) :);
                                                        have q150 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q142 _ q139) q149 (@HeckeWeil.Money.weakenEq q35 _ q34) :);
                                                        have q197 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q187 _ q193) (HeckeWeil.Money.payLeft _ _ _ q187 _ q196) q32 :);
                                                        have q198 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q189 q192 q38) q197 :); have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q201
                                                        (HeckeWeil.Money.payLeft _ _ _ q205 _ q204) q30 :); have q271 := (fun (q48 : 0 ≤ q5) => have q164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q161 q163 (@HeckeWeil.Money.weakenEq _ _
                                                        (@HeckeWeil.Money.DB.rpQ q5 1000000 999999 q48)) :); have q177 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q176 q31 q48) :);
                                                        have q178 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q165) q170 (HeckeWeil.Money.weakenEq _ _ q177) :); have q179 := (HeckeWeil.Money.stepLL _ _ _ q150
                                                        (HeckeWeil.Money.stepLL _ _ _ q164 q178) :); have q180 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q132 q144) q179 :);
                                                        have q207 := (HeckeWeil.Money.stepLT _ _ _ q206 (@HeckeWeil.Money.payLt 45715340400754530752572 _ _ _ _ q5 (@HeckeWeil.Money.payZero 45715340400754530752573 _)
                                                        (@HeckeWeil.Money.payLeft 45715340400754530752573 _ _ q205 q5 (@HeckeWeil.Money.payLeft 45715340400754530752573 q77 q80 _ q5 q53)) (HeckeWeil.Money.protectCut _ q176 q31 q48)) :);
                                                        have q221 := (HeckeWeil.Money.protectCut _ q220 (HeckeWeil.Money.protectCut _ q176 q31 q48) :); have q222 := (q17 q47 q43 q30 (HeckeWeil.Money.protectCut _ q176 q31 q48) :);
                                                        have q223 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q3) _ (@HeckeWeil.Money.Bridge.dyadic _ q3 _ (@HeckeWeil.Money.Bridge.right q3) 5) _ _ _
                                                        (HeckeWeil.Money.Bridge.right q20) q221 q222 :); have q224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q212 _ q208)
                                                        (HeckeWeil.Money.payRight _ _ _ q212 _ q215) (HeckeWeil.Money.DB.logPosLe _ _ q223 q41) :); have q233 := (q21 q47 q43 q30 (HeckeWeil.Money.protectCut _ q176 q31 q48) :);
                                                        have q234 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q3) _ (@HeckeWeil.Money.Bridge.dyadic _ q3 _ (@HeckeWeil.Money.Bridge.right q3) 6) _ _ _
                                                        (HeckeWeil.Money.Bridge.right q20) q221 q233 :); have q235 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q229 q231)
                                                        (HeckeWeil.Money.payRight _ _ _ q228 _ q232) q234 :); have q259 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q20) 0 q223 :);
                                                        have q260 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q255 (HeckeWeil.Money.payLeft _ _ _ q73 _ q258) q259 :); have q266 := (HeckeWeil.Money.stepLT _ _ _ q260
                                                        (HeckeWeil.Money.payLt _ _ _ _ _ _ q263 q265 q40) :); have q267 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q238 q241 q22) q266 :);
                                                        have q268 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q224 q235) q267 :); have q269 := (HeckeWeil.Money.stepTT _ _ _
                                                        (HeckeWeil.Money.stepLT _ _ _ q198 q207) q268 :); have q270 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q116 q180) q269 :); (HeckeWeil.Money.crash _ q270 :) :);
                                                        (HeckeWeil.Money.refuteLe _ _ q271 :)
                                                      let q278 := HeckeWeil.Money.scale 2500 q3
                                                      let q279 := HeckeWeil.Money.scale 25 q19
                                                      let q280 := HeckeWeil.Money.scale 25 q20 + q279
                                                      let q281 := q278 + q75 + q280
                                                      let q282 := HeckeWeil.Money.scale 17 q5
                                                      let q283 := q278 + q282 + q280
                                                      have q284 := HeckeWeil.Money.payScale 17 1 q281 q283 q5 (@HeckeWeil.Money.payLeft 17 _ _ _ q5 (@HeckeWeil.Money.payRight 17 q75 _ _ q5 (@HeckeWeil.Money.payLeaf 0 17 q5)))
                                                      let q285 := HeckeWeil.Money.scale 4200 q3 + q75 + q280
                                                      have q286 := HeckeWeil.Money.payScale 17 100 q281 q285 q3 (@HeckeWeil.Money.payLeft 1700 _ _ q280 q3 (@HeckeWeil.Money.payLeft 1700 q278 _ q75 q3
                                                        (@HeckeWeil.Money.payLeaf 2500 1700 q3)))
                                                      let q288 := HeckeWeil.Money.scale 1700 q3
                                                      let q289 := q288 + q75
                                                      have q290 := HeckeWeil.Money.payScale 25 100 (q289 + q280) q285 q3 (@HeckeWeil.Money.payLeft 2500 _ _ q280 q3 (@HeckeWeil.Money.payLeft 2500 _ _ q75 q3
                                                        (@HeckeWeil.Money.payLeaf 1700 2500 q3)))
                                                      have q292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25 q20) _ (HeckeWeil.Money.payLeaf 25 25 q19)
                                                      have q293 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeaf 25 25 q20)
                                                      let q294 := HeckeWeil.Money.scale 50 q20 + q279
                                                      have q295 := HeckeWeil.Money.payRight 25 q280 q294 q289 q20 q293
                                                      have q297 := HeckeWeil.Money.payRight _ _ _ q288 _ (HeckeWeil.Money.payLeaf 0 17 q5)
                                                      have q299 := HeckeWeil.Money.payScale 25 32 (q288 + q282 + q280) q283 q3 (@HeckeWeil.Money.payLeft 800 _ _ q280 q3 (@HeckeWeil.Money.payLeft 800 q288 q278 q282 q3
                                                        (@HeckeWeil.Money.payLeaf 1700 800 q3)))
                                                      have q304 := fun (q273 : q6 = q18) (q274 : q19 = q18) (q275 : q19 ≤ q20) (q276 : 0 < q5) => have q287 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q284 q286
                                                        (HeckeWeil.Money.weakenEq _ _ q273) :); have q291 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q290 (@HeckeWeil.Money.payRight 25 q280 _ q289 q19 (@HeckeWeil.Money.payRight 25 q279 _ _ q19
                                                        (@HeckeWeil.Money.payLeaf 25 25 q19))) (HeckeWeil.Money.flipEq _ _ q274) :); have q296 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q289 _ q292) q295 q275 :);
                                                        have q298 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 17 (q289 + q294)) (HeckeWeil.Money.payLeft _ _ _ q294 _ q297) q276 :); have q303 := (fun
                                                        (q277 : q20 < HeckeWeil.Money.scale 32 q3) => have q300 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q280 q294 _ q20 q293) q299 q277 :);
                                                        have q301 := (HeckeWeil.Money.stepLT _ _ _ q296 (HeckeWeil.Money.stepTT _ _ _ q298 q300) :); have q302 := (HeckeWeil.Money.stepLT _ _ _
                                                        (HeckeWeil.Money.stepLL _ _ _ q287 q291) q301 :); (HeckeWeil.Money.crash _ q302 :) :); (HeckeWeil.Money.refuteLt _ _ q303 :)
                                                      let q310 := HeckeWeil.Money.scale 9 q5
                                                      let q311 := q278 + q310 + q280
                                                      have q312 := HeckeWeil.Money.payScale 9 1 q281 q311 q5 (@HeckeWeil.Money.payLeft 9 _ _ q280 q5 (@HeckeWeil.Money.payRight 9 q75 _ q278 q5 (@HeckeWeil.Money.payLeaf 0 9 q5)))
                                                      let q313 := HeckeWeil.Money.scale 3400 q3 + q75 + q280
                                                      have q314 := HeckeWeil.Money.payScale 9 100 q281 q313 q3 (@HeckeWeil.Money.payLeft 900 _ _ q280 q3 (@HeckeWeil.Money.payLeft 900 q278 _ q75 q3 (@HeckeWeil.Money.payLeaf 2500 900 q3)))
                                                      let q316 := HeckeWeil.Money.scale 900 q3
                                                      let q317 := q316 + q75
                                                      have q318 := HeckeWeil.Money.payScale 25 100 (q317 + q280) q313 q3 (@HeckeWeil.Money.payLeft 2500 _ _ q280 q3 (@HeckeWeil.Money.payLeft 2500 _ _ q75 q3
                                                        (@HeckeWeil.Money.payLeaf 900 2500 q3)))
                                                      have q320 := HeckeWeil.Money.payRight _ _ _ q316 _ (HeckeWeil.Money.payLeaf 0 9 q5)
                                                      have q322 := HeckeWeil.Money.payScale 25 64 (q316 + q310 + q280) q311 q3 (@HeckeWeil.Money.payLeft 1600 _ _ q280 q3 (@HeckeWeil.Money.payLeft 1600 q316 q278 q310 q3
                                                        (@HeckeWeil.Money.payLeaf 900 1600 q3)))
                                                      have q327 := fun (q305 : q6 = q18) (q306 : q19 = q18) (q307 : q19 ≤ q20) (q308 : 0 < q5) => have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q312 q314
                                                        (HeckeWeil.Money.weakenEq _ _ q305) :); have q319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q318 (@HeckeWeil.Money.payRight 25 q280 _ q317 q19 q292) (HeckeWeil.Money.flipEq _ _ q306) :);
                                                        have q321 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 (q317 + q294)) (HeckeWeil.Money.payLeft _ _ _ q294 _ q320) q308 :); have q326 := (fun
                                                        (q309 : q20 ≤ HeckeWeil.Money.scale 64 q3) => have q323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q280 q294 _ q20 q293) q322 q309 :);
                                                        have q324 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 25 _ _ _ q19 q20 (@HeckeWeil.Money.payRight 25 q280 _ q317 q19 q292)
                                                        (@HeckeWeil.Money.payRight 25 q280 q294 q317 q20 q293) q307) (HeckeWeil.Money.stepTL _ _ _ q321 q323) :); have q325 := (HeckeWeil.Money.stepLT _ _ _
                                                        (HeckeWeil.Money.stepLL _ _ _ q315 q319) q324 :); (HeckeWeil.Money.crash _ q325 :) :); (HeckeWeil.Money.refuteLe _ _ q326 :)
                                                      have q333 := fun (q328 : 0 < q27) (q329 : 0 ≤ q25) => have q332 := (fun (q330 : q26 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q329 q330) q328 :);
                                                        (HeckeWeil.Money.refuteLe _ _ q332 :)
                                                      have q338 := fun (q334 : 0 < q28) => have q337 := (fun (q335 : q27 ≤ 0) => have q336 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q27) q335 :);
                                                        (HeckeWeil.Money.absurdLe _ _ q336 q334 :) :); (HeckeWeil.Money.refuteLe _ _ q337 :)
                                                      let q339 : ℝ := Nat.cast (D u)
                                                      have q340 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q339)
                                                      let q341 : ℝ := Nat.cast (seedGridV u)
                                                      have q342 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q341) (HeckeWeil.Money.NormLemma.rr q339)
                                                      have q344 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                                        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
                                                      have q345 := HeckeWeil.Money.NormLemma.tr _ _ _ q344 (HeckeWeil.Money.NormLemma.rpnat q5 4999)
                                                      have q346 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN
                                                        (L u) 5000) q345
                                                      have q347 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q26) q346
                                                      have q348 := HeckeWeil.Money.NormLemma.tr _ _ _ q347 (HeckeWeil.Money.NormLemma.ticomm q26 q25)
                                                      have q349 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q348
                                                      have q350 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q341) q349
                                                      have q351 := HeckeWeil.Money.Translate.yes _ _ q350 (@And.right _ _ (@seedGrid_boundsV u))
                                                      have q354 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q26) (HeckeWeil.Money.NormLemma.rr q2)
                                                      have q355 := HeckeWeil.Money.Translate.yes _ _ q354 (And.left (@And.right _ _ (@R_bounds u)))
                                                      have q357 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                                        (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                        (@HeckeWeil.Money.NormLemma.rpnat q2 99))
                                                      have q358 := HeckeWeil.Money.Translate.r_le _ _ _ _ q357 (HeckeWeil.Money.NormLemma.rr (P u))
                                                      have q359 := HeckeWeil.Money.Translate.yes _ _ q358 (@And.left _ _ (@P_bounds u))
                                                      let q365 := HeckeWeil.Money.scale 1 q28
                                                      have q366 := HeckeWeil.Money.payRight _ _ _ q365 _ (HeckeWeil.Money.payLeaf 0 1 q23)
                                                      let q367 := HeckeWeil.Money.scale 1 q341 + HeckeWeil.Money.scale 1 q339
                                                      have q368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q341) _ (HeckeWeil.Money.payLeaf 1 1 q339)
                                                      have q369 := HeckeWeil.Money.payLeft _ _ _ (q365 + HeckeWeil.Money.scale 0 q23) _ q368
                                                      have q372 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q23) _ (HeckeWeil.Money.payLeaf 0 1 q28)
                                                      let q373 := HeckeWeil.Money.scale 2 q341 + HeckeWeil.Money.scale 1 q339
                                                      let q374 := HeckeWeil.Money.scale 0 q28
                                                      have q375 := HeckeWeil.Money.payRight _ _ _ q374 _ (HeckeWeil.Money.payLeaf 0 1 q23)
                                                      have q377 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q339) _ (HeckeWeil.Money.payLeaf 1 1 q341)
                                                      let q378 := HeckeWeil.Money.scale 1 q23
                                                      let q379 := q374 + q378
                                                      have q380 := HeckeWeil.Money.payLeft _ _ _ q378 _ (HeckeWeil.Money.payLeaf 0 1 q28)
                                                      have q381 := HeckeWeil.Money.payRight 1 q379 (q365 + q378) q367 q28 q380
                                                      have q385 := fun (q361 : q339 = q23) (q362 : q339 < q341) (q363 : q341 ≤ q28) => have q370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q367 _ q366) q369
                                                        (HeckeWeil.Money.flipEq _ _ q361) :); have q371 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q369 (@HeckeWeil.Money.payLeft 1 q367 _ _ q341 (@HeckeWeil.Money.payLeft 1 _ _ _ q341
                                                        (@HeckeWeil.Money.payLeaf 1 1 q341))) q362 :); have q382 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q377) q381 q363 :); have q384 := (fun
                                                        (q364 : q28 ≤ q23) => have q376 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q373 _ q372) (HeckeWeil.Money.payRight _ _ _ q373 _ q375) q364 :);
                                                        have q383 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q370 q371) (HeckeWeil.Money.stepLL _ _ _ q376 q382) :); (HeckeWeil.Money.crash _ q383 :) :);
                                                        (HeckeWeil.Money.refuteLe _ _ q384 :)
                                                      have q386 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                                                      have q387 := HeckeWeil.Money.NormLemma.tr _ _ _ q386 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999999)
                                                      have q388 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) B) q387
                                                      have q389 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q339) q388
                                                      have q390 := HeckeWeil.Money.Translate.yes _ _ q389 (D_real u)
                                                      have q397 := fun (q392 : 0 < q27) (q393 : 0 ≤ q26) => have q396 := (fun (q394 : q25 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q394 q393) q392 :);
                                                        (HeckeWeil.Money.refuteLe _ _ q396 :)
                                                      have q400 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                      have q401 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      have q402 := (by norm_num : (@Eq ℝ (Nat.cast 1000001 / 10 ^ 6) (Nat.cast 1000001 * (10 ^ 6)⁻¹) :))
                                                      have q403 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
                                                      have q404 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
                                                      have q405 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                                                      have q406 := HeckeWeil.Money.NormLemma.tr _ _ _ q403 (HeckeWeil.Money.NormLemma.tr _ _ _ q404 q405)
                                                      have q407 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q406
                                                      have q408 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q407) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
                                                      have q409 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q408
                                                      have q410 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
                                                      have q411 := HeckeWeil.Money.NormLemma.tr _ _ _ q402 (HeckeWeil.Money.NormLemma.tr _ _ _ q409 q410)
                                                      have q412 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q411
                                                      have q413 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                                        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q412
                                                      have q414 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr q20) q413
                                                      have q415 := HeckeWeil.Money.Translate.yes _ _ q414 (@And.right _ _ (@P_bounds u))
                                                      have q417 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                                      let q418 := q6 + HeckeWeil.Money.scale 200 (Real.log 1)
                                                      have q420 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                                      have q425 := fun (q1 : ¬seedGridV u ≤ D u) => have q343 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q342 q1) :); have q352 := (HeckeWeil.Money.stepTL _ _ _
                                                        (HeckeWeil.Money.stepLT _ _ _ q340 q343) q351 :); have q353 := (HeckeWeil.Money.protectCut _ q333 (HeckeWeil.Money.protectCut _ q338 q352) (HeckeWeil.Money.DB.evenNN q5 2500) :);
                                                        have q356 := (HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q353 q355) :); have q360 := (HeckeWeil.Money.DB.evenPos _ 200000000
                                                        (HeckeWeil.Money.stepTL _ _ _ q356 q359) :); have q391 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q23) _ _ _ (HeckeWeil.Money.Bridge.right q28) q360
                                                        (HeckeWeil.Money.protectCut _ q385 q390 q343 q351) :); have q398 := (HeckeWeil.Money.protectCut _ q397 (HeckeWeil.Money.protectCut _ q338 q352) (HeckeWeil.Money.relax _ _ q353) :);
                                                        have q399 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q338 q352) :); have q416 := (HeckeWeil.Money.protectCut _ q272 (HeckeWeil.Money.protectCut _ q304)
                                                        (HeckeWeil.Money.protectCut _ q327) q391 (HeckeWeil.Money.DB.logPosLe _ _ q356 q359) q398 (HeckeWeil.Money.DB.logPosLe _ _ q353 q355) q399 (HeckeWeil.Money.DB.mulLogP _ _ q352) q400
                                                        (HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl) HeckeWeil.Money.LogConst.upper q415 (HeckeWeil.Money.DB.powLog q2 100) (HeckeWeil.Money.DB.powLog (P u) 200000000)
                                                        (HeckeWeil.Money.DB.powLog q5 5000) (HeckeWeil.Money.DB.mulScale 99 0 q3) :); have q419 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight 1 q418 q14 q4 q5 q417)
                                                        (HeckeWeil.Money.payZero 1 (q4 + q418)) q416 :); have q421 := (HeckeWeil.Money.Translate.unitP _ q420 (HeckeWeil.Money.stepTL _ _ _ q353 q355) :);
                                                        have q422 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right q2) HeckeWeil.Money.DB.onePos q421 :);
                                                        have q423 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ q418 q4 _ (@HeckeWeil.Money.payRight 100 _ _ q6 _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))))
                                                        (@HeckeWeil.Money.payLeft 100 q4 q18 _ q3 (@HeckeWeil.Money.payLeaf 0 100 q3)) q422 :); have q424 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q12 q16)
                                                        (HeckeWeil.Money.stepTL _ _ _ q419 q423) :); (HeckeWeil.Money.crash _ q424 :)
                                                      exact Classical.byContradiction q425))

lemma dvd_seedGridV : u.R ∣ seedGridV u :=
  dyadic_dvd ⟨_,u.R_eq⟩ (seedGrid_dyadicV u) (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := Real.log (Nat.cast (Param.r u.base))
                                                  let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                                                  let q4 := Real.log q3
                                                  have q5 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 11520000 1280000 q4)
                                                  let q6 := Real.log q2
                                                  let q7 := HeckeWeil.Money.scale 12800000 q6
                                                  let q8 : ℝ := Nat.cast (R u)
                                                  let q9 := Real.log q8
                                                  let q10 := HeckeWeil.Money.scale 256 q9
                                                  let q11 := q10 + (HeckeWeil.Money.scale 85040625 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 97840625 (Real.log 1))
                                                  have q12 := HeckeWeil.Money.payRight _ _ _ q11 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q5)
                                                  let q13 := Real.log (q3 ^ HeckeWeil.Money.NormLemma.qp 8 9)
                                                  let q14 := HeckeWeil.Money.scale 12800000 q13
                                                  let q15 := Real.log q9
                                                  let q16 := HeckeWeil.Money.scale 12800000 q15
                                                  let q17 := q3 ^ 5000
                                                  let q18 := Real.log q17
                                                  let q19 := HeckeWeil.Money.scale 256 q18
                                                  let q20 := q16 + q19
                                                  let q21 := q17 * q8
                                                  let q22 := Real.log q21
                                                  let q23 := HeckeWeil.Money.scale 256 q22 + HeckeWeil.Money.scale 85040625 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                  let q24 := q23 + (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                  let q25 := q14 + q20 + q24
                                                  let q26 := HeckeWeil.Money.scale 11520000 q4
                                                  let q27 := q7 + (q26 + HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                                  let q28 := q11 + q27
                                                  let q29 := HeckeWeil.Money.scale 12800000 q4 + HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                  have q30 := HeckeWeil.Money.payScale 256 5000 (q28 + q25) (q11 + (q7 + q29) + q25) q4 (HeckeWeil.Money.payLeft _ _ _ q25 _ q12)
                                                  have q31 := HeckeWeil.Money.payLeft _ _ _ q24 _ (@HeckeWeil.Money.payRight 256 q20 _ q14 q18 (@HeckeWeil.Money.payRight 256 q19 _ q16 q18 (@HeckeWeil.Money.payLeaf 256 256 q18)))
                                                  have q32 := HeckeWeil.Money.payLe _ _ _ _ _ _ q30 (HeckeWeil.Money.payRight _ _ _ q28 _ q31) (@HeckeWeil.Money.flipEq q18 _ (@HeckeWeil.Money.DB.powLog q3 5000))
                                                  have q33 := HeckeWeil.Money.payLeaf 97840625 12800000 (Real.log 1)
                                                  have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85040625 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q33
                                                  have q35 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q34)
                                                  let q36 := q16 + HeckeWeil.Money.scale 512 q18
                                                  let q37 := q14 + q36
                                                  have q38 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 12800000 _) (HeckeWeil.Money.payLeft _ _ _ (q37 + q24) _ q35) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                  have q39 := HeckeWeil.Money.payLeaf 0 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                  have q40 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q39
                                                  have q41 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q40)
                                                  let q42 := q10 + (HeckeWeil.Money.scale 85040625 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 110640625 (Real.log 1))
                                                  let q43 := q42 + q27
                                                  let q44 := q37 + (q23 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                  have q45 := HeckeWeil.Money.payScale 12800000 1 (q43 + q44) (q43 + (q37 + (q23 + (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q43 _ q41)
                                                  have q46 := HeckeWeil.Money.payLeaf 0 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                  have q47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q46
                                                  have q48 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q47)
                                                  have q49 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q45 (HeckeWeil.Money.payRight _ _ _ q43 _ q48)
                                                  have q50 := HeckeWeil.Money.payLeaf 12800000 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                  have q51 := HeckeWeil.Money.payRight _ _ _ q7 _ (HeckeWeil.Money.payRight _ _ _ q26 _ q50)
                                                  have q52 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payRight _ _ _ q42 _ q51)
                                                  have q53 := HeckeWeil.Money.payLe _ _ _ _ _ _ q49 q52 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                  have q54 := HeckeWeil.Money.stepLL _ _ _ q32 (HeckeWeil.Money.stepLL _ _ _ q38 q53)
                                                  have q55 := HeckeWeil.Money.payLeaf 59440625 25600000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q56 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 97840625 (Real.log 1)) _ q55
                                                  let q57 := q7 + (q26 + HeckeWeil.Money.scale 25600000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                                  have q58 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q56)
                                                  let q59 := q10 + (HeckeWeil.Money.scale 59440625 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 97840625 (Real.log 1))
                                                  let q60 := q59 + q57
                                                  have q61 := HeckeWeil.Money.payScale 12800000 2 (q60 + q44) (q11 + q57 + q44) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q44 _ q58)
                                                  have q62 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q61 (@HeckeWeil.Money.payLeft 12800000 _ _ q44 _ (@HeckeWeil.Money.payLeft 12800000 q11 q42 q57 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q34)))
                                                  have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q46
                                                  have q64 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q63)
                                                  have q65 := HeckeWeil.Money.payLe _ _ _ _ _ _ q62 (HeckeWeil.Money.payRight _ _ _ q60 _ q64) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                  let q66 := q23 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                  let q67 := q37 + q66
                                                  have q68 := HeckeWeil.Money.payLeft _ _ _ q67 _ (@HeckeWeil.Money.payRight 12800000 _ q57 q59 q6 (@HeckeWeil.Money.payLeft 12800000 _ q7 _ q6 (@HeckeWeil.Money.payLeaf 0 12800000 q6)))
                                                  have q69 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 12800000 _ _ _ _ (@HeckeWeil.Money.payRight 12800000 _ _ q59 _ (@HeckeWeil.Money.payRight 12800000 _ _ _ _
                                                    (HeckeWeil.Money.payRight _ _ _ q26 _ q50)))) q68
                                                  have q70 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 11520000 12800000 q4)
                                                  let q71 := HeckeWeil.Money.scale 0 q6
                                                  have q72 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q70)
                                                  let q74 := HeckeWeil.Money.scale 1 q3
                                                  let q75 := HeckeWeil.Money.scale 100 q2
                                                  let q77 : ℝ := Nat.cast u.base.t
                                                  let q78 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q77)
                                                  let q79 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q77
                                                  let q83 := HeckeWeil.Money.scale 100 q78
                                                  let q84 := HeckeWeil.Money.scale 100 q79 + q83
                                                  let q85 := HeckeWeil.Money.scale 0 q2 + q74 + q84
                                                  let q86 := q75 + q74 + q84
                                                  have q87 := HeckeWeil.Money.payScale 1 100 q85 q86 q2 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeft 100 _ q75 q74 q2 (@HeckeWeil.Money.payLeaf 0 100 q2)))
                                                  let q88 := HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3
                                                  have q89 := HeckeWeil.Money.payScale 1 1 q85 (q88 + q84) q3 (@HeckeWeil.Money.payLeft 1 _ _ q84 q3 (@HeckeWeil.Money.payRight 1 q74 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)))
                                                  have q91 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeaf 0 100 q79)
                                                  have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q79) _ (HeckeWeil.Money.payLeaf 100 100 q78)
                                                  have q95 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payLeaf 1 1 q3)
                                                  have q100 := fun (q73 : q74 = q75) (q76 : q78 = q79) (q80 : q78 ≤ q2) (q81 : 0 < q79) => have q90 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q87 q89 (HeckeWeil.Money.flipEq _ _ q73) :);
                                                    have q93 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q88 _ q91) (HeckeWeil.Money.payRight _ _ _ q88 _ q92) (HeckeWeil.Money.flipEq _ _ q76) :);
                                                    have q94 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q88 _ q92) (@HeckeWeil.Money.payLeft 100 q88 _ _ q2 (@HeckeWeil.Money.payLeft 100 _ q75 _ q2
                                                    (@HeckeWeil.Money.payLeaf 0 100 q2))) q80 :); have q99 := (fun (q82 : q3 ≤ 0) => have q96 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q95)
                                                    (HeckeWeil.Money.payZero 1 q86) q82 :); have q97 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q79 (@HeckeWeil.Money.payZero 100 _)
                                                    (@HeckeWeil.Money.payRight 100 _ q84 _ q79 q91) q81) q96 :); have q98 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q90 q93) (HeckeWeil.Money.stepLT _ _ _ q94 q97) :);
                                                    (HeckeWeil.Money.crash _ q98 :) :); (HeckeWeil.Money.refuteLe _ _ q99 :)
                                                  have q101 := HeckeWeil.Money.NormLemma.ticomm q77 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q102 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                  have q103 := HeckeWeil.Money.DB.rpPos _ q77 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                  have q104 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                  have q105 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                    (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q77 q77 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q77)))
                                                  have q106 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q104 q105) (Param.r_eq u.base)
                                                  have q107 := HeckeWeil.Money.DB.logPosLe _ _ q103 (HeckeWeil.Money.flipEq _ _ q106)
                                                  have q116 := fun (q108 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q109 : HeckeWeil.Money.scale 10000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q111 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                    (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q108 :); have q112 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                    (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 0 48045692 _))) q109 :); have q115 := (fun (q110 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q113 := (HeckeWeil.Money.stepTL _ _ _ q112
                                                    (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q110) :);
                                                    (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q111 q113) :) :); (HeckeWeil.Money.refuteLe _ _ q115 :)
                                                  have q117 := HeckeWeil.Money.protectCut _ q116 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                  have q118 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                  have q119 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                    (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                    (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                  have q120 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q119
                                                  have q121 := HeckeWeil.Money.NormLemma.tr _ _ _ q120 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                  have q122 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q121
                                                  have q123 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q122) (HeckeWeil.Money.NormLemma.rr q77)
                                                  have q124 := HeckeWeil.Money.Translate.yes _ _ q123 (Param.t_big u.base)
                                                  have q125 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q124
                                                  have q126 := HeckeWeil.Money.protectCut _ q100 (HeckeWeil.Money.DB.mulScale 99 0 q2) (HeckeWeil.Money.DB.rpLog _ _ _ q101 q102) q107 (HeckeWeil.Money.DB.mulPP _ _ q117 q125)
                                                  have q127 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q126)
                                                  have q128 := HeckeWeil.Money.payLe _ _ _ _ _ _ q69 (HeckeWeil.Money.payLeft _ _ _ q67 _ q72) q127
                                                  have q129 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 12800000 11520000 q4)
                                                  have q130 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q129)
                                                  let q131 := q71 + q29
                                                  let q132 := q59 + q131
                                                  let q133 := q132 + q67
                                                  have q134 := HeckeWeil.Money.payScale 1280000 9 q133 (q59 + (q71 + (HeckeWeil.Money.scale 24320000 q4 + HeckeWeil.Money.scale 12800000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 99 0)))) + q67) q4 (HeckeWeil.Money.payLeft _ _ _ q67 _ q130)
                                                  have q135 := HeckeWeil.Money.payRight _ _ _ q132 _ (@HeckeWeil.Money.payLeft 12800000 q37 _ q66 q13 (@HeckeWeil.Money.payLeft 12800000 q14 _ q36 q13
                                                    (@HeckeWeil.Money.payLeaf 12800000 12800000 q13)))
                                                  let q136 := HeckeWeil.Money.scale 25600000 q13
                                                  let q137 := q136 + q36 + q66
                                                  have q138 := HeckeWeil.Money.payScale 1280000 10 q133 (q132 + q137) q13 q135
                                                  have q139 := HeckeWeil.Money.payLe _ _ _ _ _ _ q134 q138 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q3 8 9 (@HeckeWeil.Money.relax _ q3 q126)))
                                                  have q140 := HeckeWeil.Money.stepLL _ _ _ q65 (HeckeWeil.Money.stepLL _ _ _ q128 q139)
                                                  have q141 := HeckeWeil.Money.payRight _ _ _ q16 _ (HeckeWeil.Money.payLeaf 256 256 q18)
                                                  have q142 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q141)
                                                  let q143 := HeckeWeil.Money.scale 0 q9
                                                  let q144 := q143 + (HeckeWeil.Money.scale 59440625 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 97840625 (Real.log 1)) + q131
                                                  have q145 := HeckeWeil.Money.payLeft _ _ _ q137 _ (@HeckeWeil.Money.payLeft 256 _ q59 q131 q9 (@HeckeWeil.Money.payLeft 256 q143 q10 _ q9 (@HeckeWeil.Money.payLeaf 0 256 q9)))
                                                  have q146 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q144 _ q142) q145
                                                  have q147 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85040625 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 256 256 q22)
                                                  have q148 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 12800000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 3 0))) _ q147
                                                  let q149 := q136 + q20
                                                  have q150 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q149 _ q148)
                                                  have q151 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q8)
                                                  have q152 := HeckeWeil.Money.Translate.yes _ _ q151 (And.right (@And.right _ _ (@R_bounds u)))
                                                  have q153 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q152
                                                  have q154 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 5000 q126) q153
                                                  have q155 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q154)
                                                  have q156 := HeckeWeil.Money.payLeaf 0 59440625 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q157 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 97840625 (Real.log 1)) _ q156
                                                  have q158 := HeckeWeil.Money.payLeft _ _ _ q131 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q157)
                                                  let q159 := HeckeWeil.Money.scale 512 q22
                                                  let q160 := q159 + HeckeWeil.Money.scale 85040625 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                  let q161 := q149 + (q160 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                  let q162 := q143 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 97840625 (Real.log 1)) + q131
                                                  let q163 := q162 + q161
                                                  have q164 := HeckeWeil.Money.payScale 3125 19021 q163 (q144 + q161) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q161 _ q158)
                                                  have q165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q39
                                                  have q166 := HeckeWeil.Money.payRight _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q165)
                                                  let q167 := q160 + (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                  have q168 := HeckeWeil.Money.payScale 3125 4096 q163 (q162 + (q149 + q167)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q162 _ q166)
                                                  have q169 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                  have q170 := HeckeWeil.Money.payRight _ _ _ q162 _ (@HeckeWeil.Money.payLeft 12800000 _ q149 q167 q13 (@HeckeWeil.Money.payLeft 12800000 q14 q136 q20 q13
                                                    (@HeckeWeil.Money.payLeaf 12800000 12800000 q13)))
                                                  have q171 := HeckeWeil.Money.payLeft _ _ _ q167 _ (@HeckeWeil.Money.payRight 12800000 q20 _ q14 q15 (@HeckeWeil.Money.payLeft 12800000 q16 _ q19 q15
                                                    (@HeckeWeil.Money.payLeaf 12800000 12800000 q15)))
                                                  have q172 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9) q126
                                                  have q173 := (by norm_num : (@Eq ℝ (Nat.cast 9 / 10 ^ 1) (Nat.cast 9 * (10 ^ 1)⁻¹) :))
                                                  have q174 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                  have q175 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                  have q176 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                  have q177 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q175 q176
                                                  have q178 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q174 q177)
                                                  have q179 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q178) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                  have q180 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q179
                                                  have q181 := HeckeWeil.Money.NormLemma.tr _ _ _ q180 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
                                                  have q182 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q181)
                                                  have q183 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (@HeckeWeil.Money.NormLemma.rr q2)
                                                    (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) q182
                                                  have q184 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.9) _ _ _ q183 (HeckeWeil.Money.NormLemma.rr q9)
                                                  have q185 := HeckeWeil.Money.Translate.yes _ _ q184 (@And.left _ _ (@R_bounds u))
                                                  have q186 := HeckeWeil.Money.payLe _ _ _ _ _ _ q170 (HeckeWeil.Money.payRight _ _ _ q162 _ q171) (HeckeWeil.Money.DB.logPosLe _ _ q172 q185)
                                                  have q187 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q164 q168 q169) q186
                                                  have q188 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q146 q150 q155) q187
                                                  have q189 := HeckeWeil.Money.payLeaf 0 85040625 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                  have q190 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 12800000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ q159 _ q189)
                                                  let q191 := q14 + (HeckeWeil.Money.scale 25600000 q15 + q19)
                                                  have q192 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q191 _ q190)
                                                  have q193 := HeckeWeil.Money.payLeaf 97840625 85040625 (Real.log 1)
                                                  have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q193
                                                  have q195 := HeckeWeil.Money.payLeft _ _ _ q131 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q194)
                                                  let q196 := q191 + (q159 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 12800000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 12800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                  have q197 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q206 := fun (q198 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q199 : HeckeWeil.Money.scale 10000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q201 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _
                                                    (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q198 :); have q202 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _
                                                    (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q199 :); have q205 := (fun (q200 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q203 := (HeckeWeil.Money.stepTL _ _ _ q202
                                                    (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q200) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q201 q203) :) :); (HeckeWeil.Money.refuteLe _ _ q205 :)
                                                  have q207 := HeckeWeil.Money.protectCut _ q206 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                  have q208 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q197 _ _ _ (HeckeWeil.Money.Bridge.right 1) q117 q207
                                                  have q209 := HeckeWeil.Money.payLt _ _ _ _ _ _ q192 (HeckeWeil.Money.payLeft _ _ _ q196 _ q195) q208
                                                  have q210 := HeckeWeil.Money.payLeaf 0 85040625 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 97840625 (Real.log 1)) _ q210
                                                  have q212 := HeckeWeil.Money.payLeft _ _ _ q131 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q211)
                                                  let q213 := q143 + (HeckeWeil.Money.scale 85040625 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 97840625 (Real.log 1)) + q131
                                                  have q214 := HeckeWeil.Money.payScale 85040625 1 (q162 + q196) (q213 + q196) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q196 _ q212)
                                                  have q215 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q214 (@HeckeWeil.Money.payRight 85040625 q196 _ q213 _ (HeckeWeil.Money.payRight _ _ _ q191 _ q190))
                                                  have q221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                  have q225 := fun (q216 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q217 : HeckeWeil.Money.scale 10000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q219 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                                    (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q216 :); have q220 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                    (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 0 13385692 _))) q217 :); have q224 := (fun (q218 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                    have q222 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q221 q218 :);
                                                    have q223 := (HeckeWeil.Money.stepTT _ _ _ q219 (HeckeWeil.Money.stepTL _ _ _ q220 q222) :); (HeckeWeil.Money.crash _ q223 :) :); (HeckeWeil.Money.refuteLe _ _ q224 :)
                                                  have q226 := HeckeWeil.Money.protectCut _ q225 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                  have q227 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                    (HeckeWeil.Money.Bridge.dyadic _ _ _ q197 1) HeckeWeil.Money.DB.onePos q226
                                                  have q228 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q195) q215 q227
                                                  have q229 := HeckeWeil.Money.payLeft _ _ _ (q191 + q24) _ (@HeckeWeil.Money.payLeft 256 _ q11 q131 q9 (@HeckeWeil.Money.payLeft 256 q143 q10 _ q9 (@HeckeWeil.Money.payLeaf 0 256 q9)))
                                                  let q231 : ℝ := Nat.cast (seedGridV u)
                                                  have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q231) _ (HeckeWeil.Money.payLeaf 0 1 q21)
                                                  have q235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ q234
                                                  have q236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q21) _ (HeckeWeil.Money.payLeaf 1 1 q231)
                                                  have q237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ q236
                                                  have q241 := fun (q230 : q21 ≤ q231) (q232 : q231 < q8) => have q240 := (fun (q233 : q8 < q21) => have q238 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q8 q21
                                                    (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (@HeckeWeil.Money.payLeaf 0 1 q8)) (@HeckeWeil.Money.payRight 1 _ _ _ q21 (@HeckeWeil.Money.payRight 1 _ _ _ q21
                                                    (HeckeWeil.Money.payLeaf 0 1 q21))) q233) (@HeckeWeil.Money.payLt 0 _ _ _ q231 q8 (@HeckeWeil.Money.payRight 1 _ _ _ q231 (@HeckeWeil.Money.payLeft 1 _ _ _ q231
                                                    (HeckeWeil.Money.payLeaf 1 1 q231))) (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (@HeckeWeil.Money.payLeaf 0 1 q8)) q232) :); have q239 := (HeckeWeil.Money.stepLT _ _ _
                                                    (HeckeWeil.Money.payLe _ _ _ _ _ _ q235 q237 q230) q238 :); (HeckeWeil.Money.crash _ q239 :) :); (HeckeWeil.Money.refuteLt _ _ q240 :)
                                                  have q242 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (@HeckeWeil.Money.NormLemma.rr q2)
                                                    (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
                                                  have q243 := HeckeWeil.Money.NormLemma.tr _ _ _ q242 (HeckeWeil.Money.NormLemma.rpnat q3 4999)
                                                  have q244 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q2 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q243
                                                  have q245 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q244
                                                  have q246 := HeckeWeil.Money.NormLemma.tr _ _ _ q245 (HeckeWeil.Money.NormLemma.ticomm q8 q17)
                                                  have q247 := HeckeWeil.Money.Translate.r_le _ _ _ _ q246 (HeckeWeil.Money.NormLemma.rr q231)
                                                  have q248 := HeckeWeil.Money.Translate.yes _ _ q247 (@And.left _ _ (@seedGrid_boundsV u))
                                                  have q249 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.rr q231)
                                                  have q253 := HeckeWeil.Money.payLeft _ _ _ q24 _ (@HeckeWeil.Money.payRight 12800000 q20 _ q14 q15 (@HeckeWeil.Money.payLeft 12800000 q16 _ q19 q15
                                                    (@HeckeWeil.Money.payLeaf 12800000 12800000 q15)))
                                                  have q254 := HeckeWeil.Money.payRight _ _ _ (q11 + q131) _ q253
                                                  have q255 := HeckeWeil.Money.payLeft _ _ _ q25 _ (@HeckeWeil.Money.payRight 12800000 q131 _ q11 q6 (@HeckeWeil.Money.payLeft 12800000 q71 q7 q29 q6 (@HeckeWeil.Money.payLeaf 0 12800000 q6)))
                                                  have q256 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q104
                                                  have q257 := HeckeWeil.Money.Translate.yes _ _ q256 (And.left (@And.right _ _ (@R_bounds u)))
                                                  have q258 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q9) _ _ _ (HeckeWeil.Money.Bridge.right q2) (@HeckeWeil.Money.stepTL _ _ q9 q172 q185)
                                                    (HeckeWeil.Money.DB.logPosLe _ _ q153 q257)
                                                  have q262 := fun (q1 : ¬R u ≤ seedGridV u) => have q250 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q249 q1) :); have q251 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                    (HeckeWeil.Money.Bridge.right q21) _ _ _ (HeckeWeil.Money.Bridge.right q8) q154 (HeckeWeil.Money.protectCut _ q241 q248 q250) :); have q252 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (@HeckeWeil.Money.payRight 256 _ _ q213 q22 (@HeckeWeil.Money.payRight 256 q24 q167 q191 q22 (@HeckeWeil.Money.payLeft 256 q23 q160 _ q22 q147))) q229 q251 :);
                                                    have q259 := (HeckeWeil.Money.stepLL _ _ _ q252 (HeckeWeil.Money.payLe _ _ _ _ _ _ q254 q255 q258) :); have q260 := (HeckeWeil.Money.stepTL _ _ _
                                                    (HeckeWeil.Money.stepTT _ _ _ q209 q228) q259 :); have q261 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q54 q140) (HeckeWeil.Money.stepLT _ _ _ q188 q260) :);
                                                    (HeckeWeil.Money.crash _ q261 :)
                                                  exact Classical.byContradiction q262))

lemma bins_dvdV : u.R ∣ u.D := (dvd_seedGridV u).trans (seedGrid_dvdV u)

def seedScaleV (s : ℝ) := s / u.L ^ 1003

def seedErrV := 1 / u.L ^ (1/3 : ℝ)

def seedBitsV : ℕ := u.stride * u.t

lemma seedBits_specV : u.D ≤ 2 ^ seedBitsV u := u.D_dyadic.le

set_option maxHeartbeats 4000000 in
lemma variance_gapV :
    2 * u.dim * (Real.log (seedGridV u) - Real.log u.R) / u.h ≤ seedErrV u ^ 2 := by
  rw [← Real.log_div (by (set_option backward.isDefEq.respectTransparency false in
                          let q3 := Real.log (Nat.cast (Param.r u.base))
                          let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                          let q5 := HeckeWeil.Money.scale 1 q4
                          let q6 := HeckeWeil.Money.scale 100 q3
                          let q8 : ℝ := Nat.cast u.base.t
                          let q9 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
                          let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q8
                          let q14 := HeckeWeil.Money.scale 100 q9
                          let q15 := HeckeWeil.Money.scale 100 q10 + q14
                          let q16 := HeckeWeil.Money.scale 0 q3 + q5 + q15
                          let q17 := q6 + q5 + q15
                          have q18 := HeckeWeil.Money.payScale 1 100 q16 q17 q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 _ q6 q5 q3 (@HeckeWeil.Money.payLeaf 0 100 q3)))
                          let q19 := HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4
                          have q20 := HeckeWeil.Money.payScale 1 1 q16 (q19 + q15) q4 (@HeckeWeil.Money.payLeft 1 _ _ q15 q4 (@HeckeWeil.Money.payRight 1 q5 _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
                          have q22 := HeckeWeil.Money.payLeft _ _ _ q14 _ (HeckeWeil.Money.payLeaf 0 100 q10)
                          have q23 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q10) _ (HeckeWeil.Money.payLeaf 100 100 q9)
                          have q26 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                          have q31 := fun (q2 : q5 = q6) (q7 : q9 = q10) (q11 : q9 ≤ q3) (q12 : 0 < q10) => have q21 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q18 q20 (HeckeWeil.Money.flipEq _ _ q2) :);
                            have q24 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q19 _ q22) (HeckeWeil.Money.payRight _ _ _ q19 _ q23) (HeckeWeil.Money.flipEq _ _ q7) :);
                            have q25 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q19 _ q23) (@HeckeWeil.Money.payLeft 100 q19 _ _ q3 (@HeckeWeil.Money.payLeft 100 _ q6 _ q3
                            (@HeckeWeil.Money.payLeaf 0 100 q3))) q11 :); have q30 := (fun (q13 : q4 ≤ 0) => have q27 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q26) (HeckeWeil.Money.payZero 1 q17) q13 :);
                            have q28 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q10 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q15 _ q10 q22) q12) q27 :);
                            have q29 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q21 q24) (HeckeWeil.Money.stepLT _ _ _ q25 q28) :); (HeckeWeil.Money.crash _ q29 :) :); (HeckeWeil.Money.refuteLe _ _ q30 :)
                          have q32 := HeckeWeil.Money.NormLemma.ticomm q8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have q33 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have q34 := HeckeWeil.Money.DB.rpPos _ q8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have q35 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                          have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8
                            (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q8)))
                          have q37 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q35 q36) (Param.r_eq u.base)
                          have q38 := HeckeWeil.Money.DB.logPosLe _ _ q34 (HeckeWeil.Money.flipEq _ _ q37)
                          have q47 := fun (q39 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q40 : HeckeWeil.Money.scale 10000 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q42 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q39 :);
                            have q43 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                            (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q40 :); have q46 := (fun (q41 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                            have q44 := (HeckeWeil.Money.stepTL _ _ _ q43 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                            (@HeckeWeil.Money.payZero 10000 _) q41) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q42 q44) :) :); (HeckeWeil.Money.refuteLe _ _ q46 :)
                          have q48 := HeckeWeil.Money.protectCut _ q47 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                          have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                          have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                            (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                          have q51 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q50
                          have q52 := HeckeWeil.Money.NormLemma.tr _ _ _ q51 (@HeckeWeil.Money.NormLemma.ti1' _)
                          have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q52
                          have q54 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q53) (HeckeWeil.Money.NormLemma.rr q8)
                          have q55 := HeckeWeil.Money.Translate.yes _ _ q54 (Param.t_big u.base)
                          have q56 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q55
                          have q57 := HeckeWeil.Money.protectCut _ q31 (HeckeWeil.Money.DB.mulScale 99 0 q3) (HeckeWeil.Money.DB.rpLog _ _ _ q32 q33) q38 (HeckeWeil.Money.DB.mulPP _ _ q48 q56)
                          have q58 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u)))
                          have q59 := HeckeWeil.Money.Translate.yes _ _ q58 (And.right (@And.right _ _ (@R_bounds u)))
                          have q60 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q59
                          have q61 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 5000 q57) q60
                          have q62 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                            (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
                          have q63 := HeckeWeil.Money.NormLemma.tr _ _ _ q62 (HeckeWeil.Money.NormLemma.rpnat q4 4999)
                          have q64 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q63
                          have q65 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u))) q64
                          have q66 := HeckeWeil.Money.NormLemma.tr _ _ _ q65 (@HeckeWeil.Money.NormLemma.ticomm _ _)
                          have q67 := HeckeWeil.Money.NormLemma.rr (Nat.cast (seedGridV u))
                          have q68 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q66 q67) (@And.left _ _ (@seedGrid_boundsV u))
                          have q71 := fun (q1 : @Not (@Ne ℝ (Nat.cast (seedGridV u)) 0)) => have q69 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.nnpos _ q1) :);
                            (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.stepTL _ _ _ q61 q68) q69 :)
                          exact Classical.byContradiction q71)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u)))
                                                                     have q3 := HeckeWeil.Money.Translate.yes _ _ q2 (And.right (@And.right _ _ (@R_bounds u)))
                                                                     have q4 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q3
                                                                     have q6 := fun (q1 : @Not (@Ne ℝ (Nat.cast (R u)) 0)) => have q5 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.nnpos _ q1) :);
                                                                       (HeckeWeil.Money.badPair _ _ q4 q5 :)
                                                                     exact Classical.byContradiction q6))]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : ℝ := Nat.cast u.dim
   let q4 : ℝ := Nat.cast (seedGridV u)
   let q5 : ℝ := Nat.cast (R u)
   let q6 := 2 * q3 * Real.log (q4 / q5)
   let q7 := Real.log (Nat.cast (Param.r u.base))
   have q8 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q18 := fun (q9 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q10 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q9 :); have q13 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q10 :); have q17 := (fun (q11 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q15 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q14 q11 :); have q16 := (HeckeWeil.Money.stepTT _ _ _ q12 (HeckeWeil.Money.stepTT _ _ _ q13 q15) :);
     (HeckeWeil.Money.crash _ q16 :) :); (HeckeWeil.Money.refuteLt _ _ q17 :)
   have q19 := HeckeWeil.Money.protectCut _ q18 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q20 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q8 2) HeckeWeil.Money.DB.onePos q19
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q22
   have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ q23 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q25 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q24
   let q26 : ℝ := Nat.cast u.base.t
   have q27 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q25) (HeckeWeil.Money.NormLemma.rr q26)
   have q28 := HeckeWeil.Money.Translate.yes _ _ q27 (Param.t_big u.base)
   have q29 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q28
   let q31 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q26)
   let q32 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q26
   have q35 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q31) _ (HeckeWeil.Money.payLeaf 0 1 q32)
   let q36 := HeckeWeil.Money.scale 1 q7
   have q37 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q32) _ (HeckeWeil.Money.payLeaf 1 1 q31)
   have q42 := fun (q30 : q31 = q32) (q33 : q31 ≤ q7) => have q38 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q36 _ q35) (HeckeWeil.Money.payRight _ _ _ q36 _ q37) (HeckeWeil.Money.flipEq _ _ q30) :);
     have q41 := (fun (q34 : q7 < q32) => have q39 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q31 q7 (HeckeWeil.Money.payRight _ _ _ q36 _ q37) (@HeckeWeil.Money.payLeft 1 q36 _ _ q7
     (@HeckeWeil.Money.payLeaf 1 1 q7)) q33) (@HeckeWeil.Money.payLt 0 _ _ _ q7 q32 (@HeckeWeil.Money.payLeft 1 q36 _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) (HeckeWeil.Money.payRight _ _ _ q36 _ q35) q34) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q38 q39) :) :); (HeckeWeil.Money.refuteLt _ _ q41 :)
   have q43 := HeckeWeil.Money.NormLemma.ticomm q26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q44 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q45 := HeckeWeil.Money.DB.rpPos _ q26 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q46 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
   have q47 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q26 q26
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q26)))
   have q48 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q46 q47) (Param.r_eq u.base)
   have q49 := HeckeWeil.Money.DB.logPosLe _ _ q45 (HeckeWeil.Money.flipEq _ _ q48)
   have q50 := HeckeWeil.Money.protectCut _ q42 (HeckeWeil.Money.DB.rpLog _ _ _ q43 q44) q49
   have q51 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q7) (HeckeWeil.Money.DB.mulPP _ _ q20 q29) q50
   let q53 := q7⁻¹
   have q57 := fun (q52 : q53 ≤ 0) => have q56 := (fun (q54 : 0 < q7) => have q55 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q7) q54 :); (HeckeWeil.Money.absurdLt _ _ q55 q52 :) :); (HeckeWeil.Money.refuteLt _ _ q56 :)
   let q59 := HeckeWeil.Money.NormLemma.qp 99 0 * q7
   let q60 := q59 ^ HeckeWeil.Money.NormLemma.qp 8 9
   let q61 := Real.log q5
   let q63 := Real.log q3
   let q64 := q26 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
   let q65 := Real.log q64
   let q71 := Real.log (q5⁻¹ * q4)
   let q72 := q71 * q3
   let q73 := q53 * q72
   let q74 := Real.log q73
   let q75 := Real.log q53
   let q76 := Real.log q72
   let q80 := HeckeWeil.Money.NormLemma.qp 1 0 * q73
   let q81 := Real.log q80
   let q85 := Real.log q26
   let q96 := q59 ^ 5000
   let q97 := q96 * q5
   let q98 := HeckeWeil.Money.NormLemma.qp 1 0 * q97
   let q101 := q59 ^ HeckeWeil.Money.NormLemma.qp 0 2
   let q102 := q101⁻¹
   let q103 := q102 ^ 2
   let q108 := Real.log q96
   let q109 := Real.log q59
   let q111 := Real.log q5⁻¹
   let q113 := Real.log q7
   let q115 := Real.log q103
   let q116 := Real.log q102
   let q118 := Real.log q101
   have q120 := HeckeWeil.Money.payLeaf 1811587098236886089263190614054669241712377856 1811587098236886089263190614054669241712377856 q118
   let q121 := HeckeWeil.Money.scale 1811587098236886089263190614054669241712377856 q116
   let q122 := HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 q109 + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q123 := HeckeWeil.Money.payRight _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q120)
   let q124 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 q75
   let q125 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 q115 + q124
   let q126 := HeckeWeil.Money.scale 2661888 q111
   let q127 := HeckeWeil.Money.scale 2661888 (Real.log q4)
   let q128 := q126 + q127
   let q129 := q125 + q128
   let q130 := HeckeWeil.Money.scale 2661888 q71
   let q131 := HeckeWeil.Money.scale 2661888 q61
   let q132 := q130 + q131
   let q133 := HeckeWeil.Money.scale 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000905793549118443044631595307027334620856188928 1 + q132
   let q134 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 q113
   let q135 := HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880749160128297065776012833499187295285513785358 (Real.log 1) + q134
   let q136 := q133 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q135)
   have q137 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q123)
   let q138 := Real.log q71
   let q139 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 q138
   let q140 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 q76
   let q141 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 q63
   let q142 := q139 + (q140 + q141)
   let q143 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 q74
   let q144 := q143 + HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 q81
   let q145 := HeckeWeil.Money.scale 2661888 q108
   let q146 := Real.log q97
   let q147 := HeckeWeil.Money.scale 2661888 q146
   let q148 := q145 + q147
   let q149 := q144 + q148
   let q150 := q142 + q149
   let q151 := Real.log q98
   let q152 := HeckeWeil.Money.scale 2661888 q151
   let q153 := q152 + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q154 := Real.log q32
   let q155 := HeckeWeil.Money.scale 301931183039481014877198435675778193642622976 q154
   let q156 := HeckeWeil.Money.scale 301931183039481014877198435675778193642622976 q85
   let q157 := q155 + q156
   let q158 := q153 + q157
   let q159 := HeckeWeil.Money.scale 30193118303948101487719843567577819364262297600000000 q65
   let q160 := q159 + HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q161 := q158 + (q160 + (HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q162 := q150 + q161
   have q163 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q137)
   have q164 := HeckeWeil.Money.payLeaf 1811587098236886089263190614054669241712377856 1811587098236886089263190614054669241712377856 q116
   let q165 := HeckeWeil.Money.scale 3623174196473772178526381228109338483424755712 q118
   have q166 := HeckeWeil.Money.payRight _ _ _ q122 _ (HeckeWeil.Money.payRight _ _ _ q165 _ q164)
   have q167 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q166)
   let q169 := q165 + q121
   let q170 := q122 + q169
   have q171 := HeckeWeil.Money.payRight _ _ _ q170 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q125 _ q128 q115 (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 _ _ q124 q115
     (@HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 905793549118443044631595307027334620856188928 q115)))
   have q172 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q171)
   have q174 := HeckeWeil.Money.payLeaf 0 905793549118443044631595307027334620856188928 q75
   let q175 := HeckeWeil.Money.scale 1811587098236886089263190614054669241712377856 q115
   have q176 := HeckeWeil.Money.payLeft _ _ _ q128 _ (HeckeWeil.Money.payRight _ _ _ q175 _ q174)
   have q177 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payRight _ _ _ q170 _ q176)
   have q178 := HeckeWeil.Money.payLeaf 0 905793549118443044631595307027334620856188928 q113
   have q179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880749160128297065776012833499187295285513785358
     (Real.log 1)) _ q178
   have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q179
   let q181 := q175 + HeckeWeil.Money.scale 0 q75
   have q182 := HeckeWeil.Money.payLeft _ _ _ (q170 + (q181 + q128)) _ (HeckeWeil.Money.payRight _ _ _ q133 _ q180)
   have q183 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q182)
   have q186 := HeckeWeil.Money.payRight _ _ _ q170 _ (@HeckeWeil.Money.payRight 2661888 _ q128 q181 q111 (@HeckeWeil.Money.payLeft 2661888 _ q126 q127 q111 (@HeckeWeil.Money.payLeaf 0 2661888 q111)))
   let q187 := HeckeWeil.Money.scale 0 q113
   let q188 := HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880749160128297065776012833499187295285513785358 (Real.log 1) + q187
   let q189 := HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q188
   have q190 := HeckeWeil.Money.payRight _ _ _ (q133 + q189) _ q186
   have q191 := HeckeWeil.Money.payRight _ _ _ q130 _ (HeckeWeil.Money.payLeaf 0 2661888 q61)
   have q192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000905793549118443044631595307027334620856188928 1) _ q191
   let q193 := HeckeWeil.Money.scale 0 q111 + q127
   let q194 := q181 + q193
   let q195 := q170 + q194
   have q196 := HeckeWeil.Money.payLeft _ _ _ q195 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q192)
   have q197 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q196)
   have q199 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payRight 2661888 _ q148 q144 q108 (@HeckeWeil.Money.payLeft 2661888 _ q145 q147 q108 (@HeckeWeil.Money.payLeaf 0 2661888 q108)))
   let q200 := q130 + HeckeWeil.Money.scale 0 q61
   let q201 := HeckeWeil.Money.scale 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000905793549118443044631595307027334620856188928 1 + q200 + q189
   let q202 := q201 + q195
   have q203 := HeckeWeil.Money.payRight _ _ _ q202 _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q199)
   have q204 := HeckeWeil.Money.payLeft _ _ _ q194 _ (@HeckeWeil.Money.payLeft 13309440000 q122 _ q169 q109 (@HeckeWeil.Money.payLeft 13309440000 _ _ _ q109
     (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556427213565952 13309440000 q109)))
   let q205 := HeckeWeil.Money.scale 0 q108 + q147
   let q206 := q142 + (q144 + q205)
   let q207 := q206 + q161
   have q208 := HeckeWeil.Money.payLeft _ _ _ q207 _ (HeckeWeil.Money.payRight _ _ _ q201 _ q204)
   let q209 := HeckeWeil.Money.scale 603862366078962029754396871351556440523005952 q109
   let q210 := q209 + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q169 + q194
   let q211 := q201 + q210 + q207
   have q212 := HeckeWeil.Money.payScale 2661888 5000 (q202 + q207) q211 q109 q208
   have q214 := HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q215 := HeckeWeil.Money.payLeft _ _ _ q189 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q214)
   have q216 := HeckeWeil.Money.payLeft _ _ _ q207 _ (HeckeWeil.Money.payLeft _ _ _ q210 _ q215)
   let q217 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 1 + q200
   let q218 := q217 + q189 + q210
   let q219 := q218 + q207
   have q220 := HeckeWeil.Money.payScale 30193117398154552369276798935982512336927676743811072 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q219 q211 1 q216
   have q221 := HeckeWeil.Money.payLeaf 30193117398154552369276798935982512336927676743811072 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q221
   have q223 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payLeft _ _ _ q188 _ q222)
   have q224 := HeckeWeil.Money.payLeft _ _ _ q207 _ (HeckeWeil.Money.payLeft _ _ _ q210 _ q223)
   have q225 := HeckeWeil.Money.payScale 30193117398154552369276798935982512336927676743811072 1 q219 (q217 + (HeckeWeil.Money.scale 60386234796309104738553597871965024673855353487622144
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q188) + q210 + q207) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q224
   have q227 := HeckeWeil.Money.payLeaf 30193117398154552369276798935982512336927676743811072 30193117398154552369276798935982512336927676743811072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q228 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ q159 _ q227)
   have q229 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q228)
   have q232 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382 301931183039481014877198435675778233570942976
     (Real.log 1)
   have q233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q187 _ q232)
   have q234 := HeckeWeil.Money.payLeft _ _ _ q210 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q233)
   let q235 := q159 + HeckeWeil.Money.scale 60386234796309104738553597871965024673855353487622144 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q236 := q206 + (q158 + (q235 + (HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q238 := HeckeWeil.Money.payLeaf 0 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q239 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payRight _ _ _ q209 _ q238)
   let q240 := HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382 (Real.log 1) + q187
   let q241 := q217 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q240)
   have q242 := HeckeWeil.Money.payRight _ _ _ q241 _ (HeckeWeil.Money.payLeft _ _ _ q194 _ q239)
   have q243 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556427213565952 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q244 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q243
   have q245 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q235 _ q244)
   let q246 := q209 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q247 := q246 + q169
   let q248 := q247 + q194
   let q249 := q241 + q248
   have q250 := HeckeWeil.Money.payRight _ _ _ q249 _ (HeckeWeil.Money.payRight _ _ _ q206 _ q245)
   let q251 := q206 + (q158 + (q235 + (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q252 := q249 + q251
   have q253 := HeckeWeil.Money.payScale 603862366078962029754396871351556427213565952 1 (q249 + q236) q252 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q250
   have q254 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556427213565952 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q254
   have q256 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q235 _ q255)
   have q257 := HeckeWeil.Money.payRight _ _ _ q249 _ (HeckeWeil.Money.payRight _ _ _ q206 _ q256)
   have q259 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000 1207724732157924059508793742703112854427131904
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q259
   have q261 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payLeft _ _ _ q240 _ q260)
   have q262 := HeckeWeil.Money.payLeft _ _ _ q251 _ (HeckeWeil.Money.payLeft _ _ _ q248 _ q261)
   have q263 := HeckeWeil.Money.payScale 603862366078962029754396871351556427213565952 2 q252 (q217 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000002514409021134327759208152235241102786418171904
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q240) + q248 + q251) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q262
   have q264 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382 603862366078962029754396871351556427213565952
     (Real.log 1)
   have q265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000002514409021134327759208152235241102786418171904
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q187 _ q264)
   have q266 := HeckeWeil.Money.payLeft _ _ _ q248 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q265)
   have q267 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q263 (HeckeWeil.Money.payLeft _ _ _ q251 _ q266)
   have q269 := HeckeWeil.Money.payLeaf 0 30193118303948101487719843567577819364262297600000000 q65
   have q270 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60386234796309104738553597871965024673855353487622144 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q269
   have q271 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q270
   have q272 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q271)
   let q273 := HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999881051091311336546790890031934863073479156408334 (Real.log 1) + q187
   let q274 := q217 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000002514409021134327759208152235241102786418171904
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q273) + q248
   let q275 := HeckeWeil.Money.scale 0 q65 + HeckeWeil.Money.scale 60386234796309104738553597871965024673855353487622144 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
   let q276 := q274 + (q206 + (q158 + q275))
   have q277 := HeckeWeil.Money.payScale 301931183039481014877198435675778193642622976 100000000 q276 (q274 + q251) q65 (HeckeWeil.Money.payRight _ _ _ q274 _ q272)
   have q278 := HeckeWeil.Money.payLeft _ _ _ q275 _ (@HeckeWeil.Money.payRight 301931183039481014877198435675778193642622976 q157 _ q153 q85 (@HeckeWeil.Money.payRight 301931183039481014877198435675778193642622976 q156 _ q155 q85
     (@HeckeWeil.Money.payLeaf 301931183039481014877198435675778193642622976 301931183039481014877198435675778193642622976 q85)))
   have q279 := HeckeWeil.Money.payRight _ _ _ q274 _ (HeckeWeil.Money.payRight _ _ _ q206 _ q278)
   let q280 := q155 + HeckeWeil.Money.scale 603862366078962029754396871351556387285245952 q85
   let q281 := q153 + q280 + q275
   have q282 := HeckeWeil.Money.payScale 301931183039481014877198435675778193642622976 1 q276 (q274 + (q206 + q281)) q85 q279
   have q285 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 _ q144 q205 q81 (@HeckeWeil.Money.payRight 905793549118443044631595307027334620856188928 _ _ q143 q81
     (@HeckeWeil.Money.payLeaf 0 905793549118443044631595307027334620856188928 q81)))
   have q286 := HeckeWeil.Money.payRight _ _ _ q274 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q285)
   have q287 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000002514409021134327759208152235241102786418171904 905793549118443044631595307027334620856188928
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q287
   have q289 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payLeft _ _ _ q273 _ q288)
   let q290 := q143 + HeckeWeil.Money.scale 0 q81
   let q291 := q290 + q205
   let q292 := q142 + q291 + q281
   have q293 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q248 _ q289)
   have q294 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q290 _ q205 q74 (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q143 _ _ q74
     (@HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 905793549118443044631595307027334620856188928 q74)))
   let q295 := q217 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000003420202570252770803839747542268437407274360832
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q273)
   have q296 := HeckeWeil.Money.payRight _ _ _ (q295 + q248) _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q294)
   have q298 := HeckeWeil.Money.payLeft _ _ _ q292 _ (@HeckeWeil.Money.payRight 905793549118443044631595307027334620856188928 q248 _ q295 q75 (@HeckeWeil.Money.payRight 905793549118443044631595307027334620856188928 q194 _ q247 q75
     (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q181 _ q193 q75 (HeckeWeil.Money.payRight _ _ _ q175 _ q174))))
   have q299 := HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 905793549118443044631595307027334620856188928 q76
   have q300 := HeckeWeil.Money.payRight _ _ _ q139 _ (HeckeWeil.Money.payLeft _ _ _ q141 _ q299)
   have q301 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q300)
   let q302 := q175 + q124
   let q303 := q302 + q193
   let q304 := q295 + (q247 + q303)
   have q305 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q298 (HeckeWeil.Money.payRight _ _ _ q304 _ q301)
   have q307 := HeckeWeil.Money.payLeft _ _ _ q281 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q142 _ q291 q138 (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q139 _ _ q138
     (@HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 905793549118443044631595307027334620856188928 q138)))
   have q308 := HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 905793549118443044631595307027334620856188928 q63
   let q309 := HeckeWeil.Money.scale 1811587098236886089263190614054669241712377856 q138
   have q310 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q308)
   have q311 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q310)
   have q312 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q304 _ q307) (HeckeWeil.Money.payRight _ _ _ q304 _ q311)
   have q318 := fun (q313 : 0 < q73) (q314 : 0 ≤ q53) => have q317 := (fun (q315 : q72 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q314 q315) q313 :); (HeckeWeil.Money.refuteLe _ _ q317 :)
   let q321 := q140 + HeckeWeil.Money.scale 1811587098236886089263190614054669241712377856 q63
   let q322 := q309 + q321
   let q323 := q322 + q291 + q281
   have q324 := HeckeWeil.Money.payLeft _ _ _ q323 _ (@HeckeWeil.Money.payRight 1811587098236886089263190614054669241712377856 _ _ q295 q118 (@HeckeWeil.Money.payLeft 1811587098236886089263190614054669241712377856 _ q247 q303 q118
     (@HeckeWeil.Money.payRight 1811587098236886089263190614054669241712377856 _ q169 q246 q118 (HeckeWeil.Money.payLeft _ _ _ q121 _ q120))))
   let q325 := HeckeWeil.Money.scale 1811587098236886089263190614054669241712377856 q118 + q121
   let q326 := q295 + (q246 + q325 + q303) + q323
   have q327 := HeckeWeil.Money.payScale 603862366078962029754396871351556413904125952 3 q326 (q304 + q323) q118 q324
   have q328 := HeckeWeil.Money.payLeft _ _ _ q303 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q246 _ q325 q109 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q209 _ _ q109
     (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556440523005952 603862366078962029754396871351556413904125952 q109)))
   have q329 := HeckeWeil.Money.payLeft _ _ _ q323 _ (HeckeWeil.Money.payRight _ _ _ q295 _ q328)
   have q330 := HeckeWeil.Money.payScale 603862366078962029754396871351556413904125952 1 q326 (q295 + (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 q109 + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0)) + q325 + q303) + q323) q109 q329
   have q335 := fun (q331 : 0 ≤ q53) => have q334 := (fun (q332 : q7 < 0) => have q333 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame q7) q332 :); (HeckeWeil.Money.absurdLt _ _ q333 q331 :) :);
     (HeckeWeil.Money.refuteLt _ _ q334 :)
   have q341 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556427213565952 603862366078962029754396871351556427213565952 q109
   have q342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q341
   have q343 := HeckeWeil.Money.payLeft _ _ _ q303 _ (HeckeWeil.Money.payLeft _ _ _ q325 _ q342)
   have q344 := HeckeWeil.Money.payLeft _ _ _ q323 _ (HeckeWeil.Money.payRight _ _ _ q295 _ q343)
   have q345 := HeckeWeil.Money.payRight _ _ _ q295 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556427213565952 _ _ q303 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556427213565952 _ q122 q325 _
     (@HeckeWeil.Money.payRight 603862366078962029754396871351556427213565952 _ _ _ _ q238)))
   have q346 := HeckeWeil.Money.payLeaf 0 603862366078962029754396871351556427213565952 q113
   have q347 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999881051091311336546790890031934863073479156408334
     (Real.log 1)) _ q346
   have q348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000003420202570252770803839747542268437407274360832
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q347
   let q349 := q122 + q325
   let q350 := q349 + q303
   have q351 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q348)
   have q352 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q345) (HeckeWeil.Money.payLeft _ _ _ q323 _ q351)
   have q357 := fun (q353 : 0 < q53) => have q356 := (fun (q354 : q7 ≤ 0) => have q355 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q7) q354 :); (HeckeWeil.Money.absurdLe _ _ q355 q353 :) :);
     (HeckeWeil.Money.refuteLe _ _ q356 :)
   have q363 := fun (q358 : 0 < q73) (q359 : 0 ≤ q72) => have q362 := (fun (q360 : q53 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q360 q359) q358 :); (HeckeWeil.Money.refuteLe _ _ q362 :)
   have q368 := HeckeWeil.Money.payRight _ _ _ q322 _ (@HeckeWeil.Money.payRight 2661888 _ q205 q290 q146 (@HeckeWeil.Money.payRight 2661888 _ q147 _ q146 (@HeckeWeil.Money.payLeaf 0 2661888 q146)))
   let q369 := HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 q113
   let q370 := HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999881051091311336546790890031934863073479156408334 (Real.log 1) + q369
   let q371 := HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000003420202570252770803839747542268437407274360832
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q370
   let q372 := q217 + q371 + q350
   have q373 := HeckeWeil.Money.payRight _ _ _ q372 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q368)
   let q374 := HeckeWeil.Money.scale 0 q146
   have q375 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payLeaf 0 2661888 q108)
   have q376 := HeckeWeil.Money.payRight _ _ _ q322 _ (HeckeWeil.Money.payRight _ _ _ q290 _ q375)
   have q377 := HeckeWeil.Money.payRight _ _ _ q372 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q376)
   let q378 := q322 + (q290 + (q145 + q374))
   have q379 := HeckeWeil.Money.payLeft _ _ _ (q378 + q281) _ (@HeckeWeil.Money.payLeft 2661888 _ _ q350 q61 (@HeckeWeil.Money.payLeft 2661888 q217 _ q371 q61 (@HeckeWeil.Money.payRight 2661888 q200 q132 _ q61 q191)))
   have q383 := HeckeWeil.Money.payLeft _ _ _ q275 _ (@HeckeWeil.Money.payLeft 2661888 _ q153 q280 q151 (@HeckeWeil.Money.payLeft 2661888 _ q152 _ q151 (@HeckeWeil.Money.payLeaf 0 2661888 q151)))
   let q384 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 1 + q132
   have q385 := HeckeWeil.Money.payRight _ _ _ (q384 + q371 + q350) _ (HeckeWeil.Money.payRight _ _ _ q378 _ q383)
   have q386 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000003420202570252770803839747542268437407274360832 2661888 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q386
   have q388 := HeckeWeil.Money.payRight _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q370 _ q387)
   let q389 := HeckeWeil.Money.scale 0 q151
   let q390 := q389 + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q391 := q390 + q280 + q275
   have q392 := HeckeWeil.Money.payLeft _ _ _ (q378 + q391) _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q388)
   have q393 := HeckeWeil.Money.payRight _ _ _ q322 _ (@HeckeWeil.Money.payRight 2661888 _ q148 q290 q146 (@HeckeWeil.Money.payRight 2661888 q374 q147 q145 q146 (@HeckeWeil.Money.payLeaf 0 2661888 q146)))
   let q394 := HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000003420202570252770803839747542268437407277022720
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q370
   have q395 := HeckeWeil.Money.payRight _ _ _ (q384 + q394 + q350) _ (HeckeWeil.Money.payLeft _ _ _ q391 _ q393)
   have q400 := HeckeWeil.Money.payLeft _ _ _ q131 _ (HeckeWeil.Money.payLeaf 0 2661888 q71)
   have q401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 1) _ q400
   have q402 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q401)
   let q403 := q322 + (q290 + q148)
   let q404 := q403 + q391
   have q405 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeaf 0 2661888 q111)
   have q406 := HeckeWeil.Money.payRight _ _ _ q349 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q405)
   let q407 := HeckeWeil.Money.scale 0 q71 + q131
   let q408 := HeckeWeil.Money.scale 905793549118443044631595307027334620856188928 1 + q407
   let q409 := q408 + q394
   have q410 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payRight _ _ _ q409 _ q406)
   have q411 := HeckeWeil.Money.payRight _ _ _ q349 _ (@HeckeWeil.Money.payRight 2661888 q128 _ q302 _ (@HeckeWeil.Money.payRight 2661888 q127 _ q126 _ (@HeckeWeil.Money.payLeaf 2661888 2661888 _)))
   have q412 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payRight _ _ _ q409 _ q411)
   have q416 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880145297762218103746258436627835738858300219406 301931183039481014877198435675778193642622976
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q417 := HeckeWeil.Money.payLeft _ _ _ q157 _ (HeckeWeil.Money.payRight _ _ _ q389 _ q416)
   have q418 := HeckeWeil.Money.payRight _ _ _ q403 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q417)
   let q419 := q126 + HeckeWeil.Money.scale 5323776 (Real.log q4)
   let q420 := q349 + (q302 + q419)
   let q421 := q409 + q420
   have q422 := HeckeWeil.Money.payRight _ _ _ q390 _ (@HeckeWeil.Money.payRight 301931183039481014877198435675778193642622976 q156 _ q155 q85
     (@HeckeWeil.Money.payLeaf 301931183039481014877198435675778193642622976 301931183039481014877198435675778193642622976 q85))
   have q423 := HeckeWeil.Money.payLeft 301931183039481014877198435675778193642622976 (q390 + q157) (q390 + q280) q275 q85 q422
   have q424 := HeckeWeil.Money.payRight _ _ _ q421 _ (HeckeWeil.Money.payRight _ _ _ q403 _ q423)
   have q425 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q421 _ q418) q424
   let q426 := q389 + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880145297762218103746258436627835738858300219406 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q427 := HeckeWeil.Money.payRight _ _ _ q426 _ (@HeckeWeil.Money.payLeft 301931183039481014877198435675778193642622976 q155 _ q156 q154
     (@HeckeWeil.Money.payLeaf 301931183039481014877198435675778193642622976 301931183039481014877198435675778193642622976 q154))
   have q428 := HeckeWeil.Money.payRight _ _ _ q403 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q427)
   have q432 := HeckeWeil.Money.payLeaf 2113518281276367104140389049730447475285982720 435561416591958343469082500519078366083780680089600000000000000000000000000000000000000000000000000000000001306684288976403699699358492537989931991040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q433 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q432
   have q434 := HeckeWeil.Money.payRight _ _ _ q408 _ (HeckeWeil.Money.payLeft _ _ _ q370 _ q433)
   let q435 := HeckeWeil.Money.scale 603862366078962029754396871351556387285245952 q154 + q156
   let q436 := q426 + q435 + q275
   let q437 := q403 + q436
   have q438 := HeckeWeil.Money.payLeft _ _ _ q437 _ (HeckeWeil.Money.payLeft _ _ _ q420 _ q434)
   let q439 := HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2113518281276367104140389049730447475285982720 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q370
   let q440 := q408 + q439 + q420 + q437
   have q441 := HeckeWeil.Money.payScale 43556141659195834346908250051907836608378068008960000000000000000000000000000000000000000000000000000000000130668428897640369969935849253798993199104 10000 q440 (q421 + q437) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q438
   have q442 := HeckeWeil.Money.payLeft _ _ _ q420 _
     (@HeckeWeil.Money.payLeft 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000905793549118443044631595307027334620856188928 q408 _ q439 _
     (@HeckeWeil.Money.payLeft 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000905793549118443044631595307027334620856188928 _ _ q407 _
     (@HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000905793549118443044631595307027334620856188928 _)))
   let q443 := HeckeWeil.Money.scale 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000001811587098236886089263190614054669241712377856 1 + q407
   let q444 := q443 + q439
   have q445 := HeckeWeil.Money.payScale 43556141659195834346908250051907836608378068008960000000000000000000000000000000000000000000000000000000000130668428897640369969935849253798993199104 6932 q440 (q444 + q420 + q437) 1
     (HeckeWeil.Money.payLeft _ _ _ q437 _ q442)
   have q446 := HeckeWeil.Money.payLeft _ _ _ q419 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 _ q175 q124 q115
     (@HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 905793549118443044631595307027334620856188928 q115))
   have q447 := HeckeWeil.Money.payRight _ _ _ q444 _ (HeckeWeil.Money.payRight _ _ _ q349 _ q446)
   have q448 := HeckeWeil.Money.payLeft _ _ _ q148 _ (@HeckeWeil.Money.payRight 905793549118443044631595307027334620856188928 _ _ q143 q81 (@HeckeWeil.Money.payLeaf 0 905793549118443044631595307027334620856188928 q81))
   have q449 := HeckeWeil.Money.payLeft _ _ _ q436 _ (HeckeWeil.Money.payRight _ _ _ q322 _ q448)
   have q450 := HeckeWeil.Money.payRight _ _ _ (q444 + (q349 + (q125 + q419))) _ q449
   have q457 := HeckeWeil.Money.payLeaf 2661888 2661888 (Real.log q4)
   have q458 := HeckeWeil.Money.payRight _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q457)
   have q459 := HeckeWeil.Money.payRight _ _ _ q444 _ (HeckeWeil.Money.payRight _ _ _ q349 _ q458)
   let q460 := q322 + q149
   have q461 := HeckeWeil.Money.payLeft _ _ _ (q460 + q436) _ q459
   have q462 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880145297762218103746258436627835738858300219406 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 2661888 q151)
   have q463 := HeckeWeil.Money.payLeft _ _ _ q275 _ (HeckeWeil.Money.payLeft _ _ _ q435 _ q462)
   let q464 := q349 + q129
   let q465 := q444 + q464
   have q466 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payRight _ _ _ q460 _ q463)
   have q468 := HeckeWeil.Money.payLeaf 0 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880145297762218103746258436627835738858300219406 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q469 := HeckeWeil.Money.payLeft _ _ _ q435 _ (HeckeWeil.Money.payRight _ _ _ q152 _ q468)
   have q470 := HeckeWeil.Money.payRight _ _ _ q460 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q469)
   have q471 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999881051091311336546790890031934863073479156408334 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880145297762218103746258436627835738858300219406
     (Real.log 1)
   have q472 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2113518281276367104140389049730447475285982720 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q471)
   have q473 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q472)
   let q474 := q152 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q475 := HeckeWeil.Money.payLeft _ _ _ (q460 + (q474 + q435 + q275)) _ q473
   have q481 := fun (q476 : 0 < q32) (q477 : 0 ≤ q26) => have q480 := (fun (q478 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q478 q477) q476 :);
     (HeckeWeil.Money.refuteLe _ _ q480 :)
   have q486 := HeckeWeil.Money.payRight _ _ _ q474 _ (@HeckeWeil.Money.payLeft 301931183039481014877198435675778193642622976 q155 _ q156 q154
     (@HeckeWeil.Money.payLeaf 301931183039481014877198435675778193642622976 301931183039481014877198435675778193642622976 q154))
   have q487 := HeckeWeil.Money.payRight _ _ _ q460 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q486)
   have q488 := HeckeWeil.Money.payRight _ _ _ (q443 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2113518281276367104140389049730447475285982720 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 871122833183916686938165001038156732167561360179199999999999999999999999999999999999999999999999999999999761196389073554650537148468562698812337456627740
     (Real.log 1) + q369)) + q464) _ q487
   have q489 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556427213565952 301931183039481014877198435675778193642622976 q113
   have q490 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 871122833183916686938165001038156732167561360179199999999999999999999999999999999999999999999999999999999761196389073554650537148468562698812337456627740
     (Real.log 1)) _ q489
   have q491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2113518281276367104140389049730447475285982720 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q490
   have q492 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q491)
   let q493 := q460 + (q474 + q157 + q275)
   have q495 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880749160128297065776012833499187295285513785358 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382
     (Real.log 1)
   have q496 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2113518281276367104140389049730447475285982720 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q495)
   have q497 := HeckeWeil.Money.payLeft _ _ _ q464 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q496)
   have q498 := HeckeWeil.Money.payLeaf 2113518281276367104140389049730447475285982720 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q498
   have q500 := HeckeWeil.Money.payRight _ _ _ q443 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q499)
   have q501 := HeckeWeil.Money.payLeft _ _ _ q493 _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q500)
   let q502 := q443 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999882560747226533951865276024113241964527228825102
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q135) + q464
   have q503 := HeckeWeil.Money.payScale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382 1
     (q443 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2113518281276367104140389049730447475285982720 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q135) + q464 + q493) (q502 + q493) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q501
   have q504 := HeckeWeil.Money.payLeaf 0 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999880447228945257584761135635063511517051942842382 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q505 := HeckeWeil.Money.payLeft _ _ _ q157 _ (HeckeWeil.Money.payRight _ _ _ q152 _ q504)
   have q506 := HeckeWeil.Money.payRight _ _ _ q460 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q505)
   have q507 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q503 (HeckeWeil.Money.payRight _ _ _ q502 _ q506)
   have q510 := HeckeWeil.Money.payRight _ _ _ q460 _ (@HeckeWeil.Money.payRight 30193117398154552369276798935982512336927676743811072 _ q275 q158 _ (@HeckeWeil.Money.payLeft 30193117398154552369276798935982512336927676743811072 _ _ _ _
     (@HeckeWeil.Money.payRight 30193117398154552369276798935982512336927676743811072 _ _ _ _ q227)))
   have q511 := HeckeWeil.Money.payLeaf 0 30193117398154552369276798935982512336927676743811072 q65
   have q512 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q511
   have q513 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q512
   have q514 := HeckeWeil.Money.payRight _ _ _ q460 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q513)
   let q516 := q158 + (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072 q65 + HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q517 := HeckeWeil.Money.payLeft _ _ _ q516 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 _ q322 q149 q138 (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q139 q309 q321 q138
     (@HeckeWeil.Money.payLeaf 905793549118443044631595307027334620856188928 905793549118443044631595307027334620856188928 q138)))
   let q518 := HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999998502321513694661578120223412740795996821007886
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q135
   let q519 := HeckeWeil.Money.scale 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000905793549118443044631595307027334620856188928 1 + q407 + q518 + q464
   have q520 := HeckeWeil.Money.payLeft _ _ _ q464 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 _ q443 q518 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 _ _ q407 _
     (@HeckeWeil.Money.payLeaf 301931173981545523692767989359825123369276767438110720000000000000000000000000000000000000000000000000000000905793549118443044631595307027334620856188928 905793549118443044631595307027334620856188928 _)))
   let q521 := q460 + q516
   have q522 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q519 _ q517) (HeckeWeil.Money.payLeft _ _ _ q521 _ q520)
   have q523 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999882560747226533951865276024113241964527228825102 115941574287160709712844199299498831469592182784
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q524 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q523
   have q525 := HeckeWeil.Money.payRight _ _ _ q443 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q524)
   have q526 := HeckeWeil.Money.payLeft _ _ _ q521 _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q525)
   let q527 := q502 + q521
   have q528 := HeckeWeil.Money.payScale 905793549118443044631595307027334620856188928 128 q527 (q443 + q518 + q464 + q521) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q526
   have q529 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q522 (HeckeWeil.Money.payNeg _ _ _ _ q528)
   let q530 := q139 + q321 + q149 + q516
   have q531 := HeckeWeil.Money.payScale 2661888 340282366920938463463374607431768211456 (q519 + q530) q527 (q138 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q529
   have q532 := HeckeWeil.Money.payLeft _ _ _ q530 _ (@HeckeWeil.Money.payLeft 2661888 _ _ q464 q71 (@HeckeWeil.Money.payLeft 2661888 _ q133 q518 q71 (@HeckeWeil.Money.payRight 2661888 q407 q132 _ q71 q400)))
   have q538 := fun (q533 : 0 < q72) (q534 : 0 ≤ q3) => have q537 := (fun (q535 : q71 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q535 q534) q533 :); (HeckeWeil.Money.refuteLe _ _ q537 :)
   let q542 := q133 + q518 + q464
   have q543 := HeckeWeil.Money.payRight _ _ _ q542 _ (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q150 _ q516 q63 (@HeckeWeil.Money.payLeft 905793549118443044631595307027334620856188928 q142 _ q149 q63
     (@HeckeWeil.Money.payRight 905793549118443044631595307027334620856188928 _ q321 q139 q63 (HeckeWeil.Money.payRight _ _ _ q140 _ q308))))
   have q544 := HeckeWeil.Money.payLeaf 30193117398154552369276798935982512336927676743811072 905793549118443044631595307027334620856188928 q65
   have q545 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q544
   have q546 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q545
   have q547 := HeckeWeil.Money.payRight _ _ _ q150 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q546)
   have q549 := HeckeWeil.Money.payRight _ _ _ q542 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556427213565952 q161 _ q150 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556427213565952 _ _ q158 _
     (@HeckeWeil.Money.payRight 603862366078962029754396871351556427213565952 _ _ q160 _ q244)))
   let q550 := q542 + q162
   have q551 := HeckeWeil.Money.payScale 147427335468496589295507048669813580862687 4096 q550 (q542 + (q150 + (q158 + (q160 + (HeckeWeil.Money.scale 1207724732157924059508793742703112854427131904 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 603862366078962029754396871351556427213565952 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q549
   have q552 := HeckeWeil.Money.payLeaf 435561416591958343469082500519078366083780680089599999999999999999999999999999999999999999999999999999999998502321513694661578120223412740795996821007886 2804362775281742121579135079797193935170032114
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30193117398154552369276798935982512336927676743811072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q552
   have q554 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q553)
   have q555 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q554)
   have q556 := HeckeWeil.Money.payScale 147427335468496589295507048669813580862687 19022 q550 (q136 + q464 + q162) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q555
   have q562 := fun (q58 : q31 = q32 → q60 ≤ q61 → q61 ≤ q7 → 0 < q60 → q7 ≤ q31 → 0 < q32) (q62 : q63 ≤ q65) (q66 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q65) (q67 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q68 : q32 ≤ q7) (q69 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q70 : q74 = q75 + q76) (q77 : q7 ≤ q31) (q78 : q31 = q32)
     (q79 : q81 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q74) (q82 : 0 < q73) (q83 : 0 < q5⁻¹) (q84 : HeckeWeil.Money.scale 100000000 q65 = HeckeWeil.Money.scale 1 q85) (q86 : q61 ≤ q7) (q87 : 0 < q5)
     (q88 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q89 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q90 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q91 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q92 : Real.log 1 = 0) (q93 : 0 ≤ q26) (q94 : q60 ≤ q61) (q95 : q4 ≤ q98) (q99 : q97 ≤ q4) (q100 : q103 < q80)
     (q104 : 0 ≤ q3) (q105 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q106 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q107 : q108 = HeckeWeil.Money.scale 5000 q109) (q110 : q111 = -q61) (q112 : q75 = -q113) (q114 : q115 = HeckeWeil.Money.scale 2 q116) (q117 : q116 = -q118) => have q168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q163
     (HeckeWeil.Money.payLeft _ _ _ q162 _ q167) (@HeckeWeil.Money.flipEq q116 _ q117) :); have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 905793549118443044631595307027334620856188928 2 _ _ q116
     (HeckeWeil.Money.payLeft _ _ _ q162 _ q167)) q172 (@HeckeWeil.Money.flipEq q115 _ q114) :); have q184 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q177) q183 (HeckeWeil.Money.weakenEq _ _ q112) :);
     have q185 := (HeckeWeil.Money.stepLL _ _ _ q168 (HeckeWeil.Money.stepLL _ _ _ q173 q184) :); have q198 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q190) q197 (HeckeWeil.Money.weakenEq _ _ q110) :);
     have q213 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q203 q212 (@HeckeWeil.Money.weakenEq q108 _ q107) :); have q226 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q220 q225 (@HeckeWeil.Money.flipEq _ _ q106) :);
     have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q224 (HeckeWeil.Money.payRight _ _ _ q218 _ q229) (@HeckeWeil.Money.flipEq _ _ q105) :); have q231 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q198 q213)
     (HeckeWeil.Money.stepLL _ _ _ q226 q230) :); have q237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q234) (@HeckeWeil.Money.payZero 301931183039481014877198435675778233570942976 _)
     (HeckeWeil.Money.weakenEq _ _ q92) :); have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q242) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q253 q257) (@HeckeWeil.Money.weakenEq _ _ q90) :);
     have q268 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q257 q267 (@HeckeWeil.Money.weakenEq _ _ q89) :); have q283 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q277 q282 (@HeckeWeil.Money.weakenEq _ _ q84) :);
     have q284 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q237 q258) (HeckeWeil.Money.stepLL _ _ _ q268 q283) :); have q297 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q286 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q293 q296)
     (@HeckeWeil.Money.weakenEq q81 _ q79) :); have q306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q296 q305 (@HeckeWeil.Money.weakenEq q74 _ q70) :); have q508 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q493 _ q497) q507 q67 :); have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q502 _ q510) (HeckeWeil.Money.payRight _ _ _ q502 _ q514) q66 :);
     have q548 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q543 (HeckeWeil.Money.payRight _ _ _ q542 _ q547) q62 :); have q557 := (HeckeWeil.Money.stepLL _ _ _ q548 (HeckeWeil.Money.payLe _ _ _ _ _ _ q551 q556 q88) :); have q561 := (fun
     (q119 : 0 ≤ q53) => have q319 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q318 q82 q119) :); have q320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q304 _ q301) q312
     (HeckeWeil.Money.weakenEq _ _ q319) :); have q336 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q7) (HeckeWeil.Money.protectCut _ q335 q119) :); have q337 := (HeckeWeil.Money.weakenEq _ _
     (HeckeWeil.Money.DB.rpQ _ 0 2 q336) :); have q338 := (HeckeWeil.Money.stepLL _ _ _ q320 (HeckeWeil.Money.payLe _ _ _ _ _ _ q327 q330 q337) :); have q339 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q297 q306) q338 :);
     have q340 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q185 q231) (HeckeWeil.Money.stepLL _ _ _ q284 q339) :); have q364 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q318 q82 q119) :);
     have q365 := (HeckeWeil.Money.protectCut _ q357 (HeckeWeil.Money.protectCut _ q363 q82 q364) :); have q366 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q7) q365 :); have q367 := (HeckeWeil.Money.weakenEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q366) :); have q380 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 5000 q366) q87 :); have q381 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q380) :);
     have q382 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q373 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q377 q379) q381 :); have q396 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q97) q380 :);
     have q397 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q396) :); have q398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q385 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q392 q395) q397 :);
     have q399 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q344 q352 q367) (HeckeWeil.Money.stepLL _ _ _ q382 q398) :); have q413 := (HeckeWeil.Money.DB.mulPP _ _ q83 (HeckeWeil.Money.stepTL _ _ _ q380 q99) :);
     have q414 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q413) :); have q415 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q404 _ q402) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q410 q412) q414 :);
     have q429 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9) q366 :); have q430 := (HeckeWeil.Money.DB.mulLogP _ _ (q58 q78 q94 q86 q429 q77) :); have q431 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q425
     (HeckeWeil.Money.payRight _ _ _ q421 _ q428) (HeckeWeil.Money.flipEq _ _ q430) :); have q451 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 2) q366 :); have q452 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.invSame q101) q451 :); have q453 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.evenPos _ 2 q452) q100 :); have q454 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q437 _ q447) q450 q453 :); have q455 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q441 q445 q91) q454 :); have q456 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q415 q431) q455 :); have q467 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q380 q99) q95 :); have q482 := (HeckeWeil.Money.protectCut _ q481 (q58 q78 q94 q86 q429 q77) q93 :);
     have q483 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q8 _ _ _ (HeckeWeil.Money.Bridge.right 1) q482 q69 :); have q484 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q465 _ q470) q475 q483 :);
     have q485 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q461 q466 q467) q484 :); have q494 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q488 (HeckeWeil.Money.payLeft _ _ _ q493 _ q492)
     (@HeckeWeil.Money.Bridge.cmpLe _ q32 q154 (@HeckeWeil.Money.Bridge.right q32) _ q7 q113 (HeckeWeil.Money.Bridge.right q7) (q58 q78 q94 q86 q429 q77) q68) :); have q509 := (HeckeWeil.Money.stepTT _ _ _ q485
     (HeckeWeil.Money.stepLT _ _ _ q494 q508) :); have q539 := (HeckeWeil.Money.protectCut _ q538 (HeckeWeil.Money.protectCut _ q318 q82 q119) q104 :); have q540 := (HeckeWeil.Money.Bridge.tangent _ _ _
     (HeckeWeil.Money.Bridge.right q71) 128 q539 :); have q541 := (HeckeWeil.Money.stepLL _ _ _ q515 (HeckeWeil.Money.payLe _ _ _ _ _ _ q531 q532 q540) :); have q558 := (HeckeWeil.Money.stepTL _ _ _ q509
     (HeckeWeil.Money.stepLL _ _ _ q541 q557) :); have q559 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q399 q456) q558 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q340 q559) :) :);
     (HeckeWeil.Money.refuteLe _ _ q561 :)
   have q569 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q32) _ (HeckeWeil.Money.payLeaf 0 1 q31)
   let q570 := HeckeWeil.Money.scale 1 q61
   let q571 := HeckeWeil.Money.scale 1 q60
   let q572 := q36 + q571
   have q573 := HeckeWeil.Money.payRight _ _ _ q572 _ (HeckeWeil.Money.payRight _ _ _ q570 _ q569)
   let q574 := HeckeWeil.Money.scale 0 q31
   have q575 := HeckeWeil.Money.payLeft _ _ _ q574 _ (HeckeWeil.Money.payLeaf 1 1 q32)
   have q576 := HeckeWeil.Money.payRight _ _ _ q572 _ (HeckeWeil.Money.payRight _ _ _ q570 _ q575)
   have q578 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payLeaf 0 1 q60)
   let q579 := HeckeWeil.Money.scale 2 q32 + q574
   have q580 := HeckeWeil.Money.payLeft _ _ _ (q570 + q579) _ q578
   have q581 := HeckeWeil.Money.payLeft _ _ _ q579 _ (HeckeWeil.Money.payLeaf 1 1 q61)
   have q582 := HeckeWeil.Money.payRight 1 (q570 + q579) (HeckeWeil.Money.scale 2 q61 + q579) (q36 + HeckeWeil.Money.scale 0 q60) q61 q581
   have q590 := fun (q563 : q31 = q32) (q564 : q60 ≤ q61) (q565 : q61 ≤ q7) (q566 : 0 < q60) (q567 : q7 ≤ q31) => have q577 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q573 q576 (HeckeWeil.Money.weakenEq _ _ q563) :);
     have q583 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q582 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payLeft 1 q36 _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7))) q565 :); have q584 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q580 q582 q564) q583 :); have q585 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q572 _ _ q7 (@HeckeWeil.Money.payLeft 1 q36 _ q571 q7
     (@HeckeWeil.Money.payLeaf 1 1 q7))) q573 q567 :); have q589 := (fun (q568 : q32 ≤ 0) => have q586 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q32 _ (@HeckeWeil.Money.payRight 1 _ _ _ q32
     (HeckeWeil.Money.payRight _ _ _ q570 _ q575)) (@HeckeWeil.Money.payZero 1 _) q568) q585 :); have q587 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q60 (@HeckeWeil.Money.payZero 1 _)
     (@HeckeWeil.Money.payLeft 1 _ _ _ q60 (@HeckeWeil.Money.payRight 1 _ q571 _ q60 (HeckeWeil.Money.payLeaf 0 1 q60))) q566) q586 :); have q588 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q577 q584) q587 :);
     (HeckeWeil.Money.crash _ q588 :) :); (HeckeWeil.Money.refuteLe _ _ q589 :)
   have q591 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q3)
   have q592 := HeckeWeil.Money.Translate.yes _ _ q591 (And.left (dim_bounds u))
   have q593 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q592
   let q595 : ℝ := Nat.cast u.Y
   let q598 := HeckeWeil.Money.scale 1 q64
   have q599 := HeckeWeil.Money.payLeft _ _ _ q598 _ (HeckeWeil.Money.payLeaf 0 1 q595)
   have q600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q599
   have q601 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q595) _ (HeckeWeil.Money.payLeaf 1 1 q64)
   have q602 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q601
   have q606 := fun (q594 : q595 ≤ q64) (q596 : q3 ≤ q595) => have q605 := (fun (q597 : q64 < q3) => have q603 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q64 q3 q602 (@HeckeWeil.Money.payLeft 1 _ _ _ q3
     (@HeckeWeil.Money.payLeaf 1 1 q3)) q597) (@HeckeWeil.Money.payLe 1 _ _ _ q3 q595 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) q600 q596) :); have q604 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q600 q602 q594) q603 :); (HeckeWeil.Money.crash _ q604 :) :); (HeckeWeil.Money.refuteLt _ _ q605 :)
   have q607 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 8) (Nat.cast 1 * (10 ^ 8)⁻¹) :))
   have q608 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
   have q609 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q610 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q611 := HeckeWeil.Money.NormLemma.tr _ _ _ q608 (HeckeWeil.Money.NormLemma.tr _ _ _ q609 q610)
   have q612 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q611
   have q613 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q612) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
   have q614 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q613
   have q615 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q616 := HeckeWeil.Money.NormLemma.tr _ _ _ q607 (HeckeWeil.Money.NormLemma.tr _ _ _ q614 q615)
   have q617 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q616
   have q618 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q26) q617
   have q619 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q595) q618
   have q620 := HeckeWeil.Money.Translate.yes _ _ q619 (y_small u)
   have q621 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q595)
   have q622 := HeckeWeil.Money.Translate.yes _ _ q621 (And.right (dim_bounds u))
   have q623 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q3) _ _ _ (HeckeWeil.Money.Bridge.right q64) q593 (HeckeWeil.Money.protectCut _ q606 q620 q622)
   have q627 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
     (HeckeWeil.Money.payLeaf 1 1 q64)
   have q628 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q595) _ q627
   have q629 := HeckeWeil.Money.payLeaf 1 1 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q630 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q595) _ (HeckeWeil.Money.payRight _ _ _ q598 _ q629)
   have q634 := fun (q624 : q595 ≤ q64) (q625 : Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q595) => have q633 := (fun
     (q626 : q64 < Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have q631 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q628 q630 q626) (@HeckeWeil.Money.payLe 1 _ _ _ _ q595 q630 (@HeckeWeil.Money.payLeft 1 _ _ _ q595 (HeckeWeil.Money.payLeaf 0 1 q595)) q625) :); have q632 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q595 q64 (@HeckeWeil.Money.payLeft 1 _ _ _ q595 (HeckeWeil.Money.payLeaf 0 1 q595)) (@HeckeWeil.Money.payRight 1 _ _ _ q64 (@HeckeWeil.Money.payLeft 1 q598 _ _ q64
     (HeckeWeil.Money.payLeaf 1 1 q64))) q624) q631 :); (HeckeWeil.Money.crash _ q632 :) :); (HeckeWeil.Money.refuteLt _ _ q633 :)
   have q635 := HeckeWeil.Money.protectCut _ q634 q620 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q595 _ q595 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q25) (HeckeWeil.Money.NormLemma.rr q595)) (@y_big u))
   have q636 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q64) (@Real.exp_pos _) q635
   have q642 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q646 := fun (q637 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q638 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q640 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q637 :); have q641 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q638 :); have q645 := (fun (q639 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q643 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q642 q639 :); have q644 := (HeckeWeil.Money.stepTT _ _ _ q640 (HeckeWeil.Money.stepTL _ _ _ q641 q643) :);
     (HeckeWeil.Money.crash _ q644 :) :); (HeckeWeil.Money.refuteLe _ _ q645 :)
   have q647 := HeckeWeil.Money.protectCut _ q646 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q648 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q8 1) HeckeWeil.Money.DB.onePos q647
   have q657 := fun (q649 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q650 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q652 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q649 :);
     have q653 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q650 :); have q656 := (fun (q651 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q654 := (HeckeWeil.Money.stepTL _ _ _ q653
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q651) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q652 q654) :) :); (HeckeWeil.Money.refuteLe _ _ q656 :)
   have q658 := HeckeWeil.Money.protectCut _ q657 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q663 := fun (q659 : 0 < q80) => have q662 := (fun (q660 : q73 ≤ 0) => have q661 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q73) q660 :); (HeckeWeil.Money.absurdLe _ _ q661 q659 :) :);
     (HeckeWeil.Money.refuteLe _ _ q662 :)
   have q664 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q3)
   have q665 := HeckeWeil.Money.NormLemma.co Real.log _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv q4 q5) (@HeckeWeil.Money.NormLemma.ticomm q4 _))
   have q666 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q664 q665
   have q667 := HeckeWeil.Money.NormLemma.tr _ _ _ q666 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q3 q71) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q72 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q3 q71)))
   have q668 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q667 (HeckeWeil.Money.NormLemma.rr q53)
   have q669 := HeckeWeil.Money.NormLemma.tr _ _ _ q668 (@HeckeWeil.Money.NormLemma.tr _ _ q80 (@HeckeWeil.Money.NormLemma.tiass _ q72 q53) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q73 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q72 q53)))
   have q670 := HeckeWeil.Money.NormLemma.tr _ (q6 * q53) _ (HeckeWeil.Money.Translate.rdiv q6 (h u)) q669
   have q671 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q672 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
   have q673 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
   have q674 := HeckeWeil.Money.NormLemma.tr _ _ _ q673 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
   have q675 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q674
   have q676 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
   have q677 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q675 q676)
   have q678 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q59 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q7 _)) q677
   have q679 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q678)
   have q680 := HeckeWeil.Money.NormLemma.tr _ _ _ q679 (HeckeWeil.Money.NormLemma.ti1' q102)
   have q681 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q7 * 100) (1 / 3)))) _ q672 q680
   have q682 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q681 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q683 := HeckeWeil.Money.NormLemma.tr _ _ _ q682 (HeckeWeil.Money.NormLemma.rpnat q102 1)
   have q684 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (seedErrV u) 2) q683
   have q688 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q5)
   have q689 := HeckeWeil.Money.Translate.yes _ _ q688 (And.right (@And.right _ _ (@R_bounds u)))
   have q690 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q689
   have q691 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q46
   have q692 := HeckeWeil.Money.Translate.yes _ _ q691 (And.left (@And.right _ _ (@R_bounds u)))
   have q693 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q690 q692) (HeckeWeil.Money.weakenEq _ _ q48)
   have q694 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q5) q690
   have q695 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q26)
   have q696 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q697 := (by norm_num : (@Eq ℝ (Nat.cast 9 / 10 ^ 1) (Nat.cast 9 * (10 ^ 1)⁻¹) :))
   have q698 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q699 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q700 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q701 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q699 q700
   have q702 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q698 q701)
   have q703 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q702) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q704 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q703
   have q705 := HeckeWeil.Money.NormLemma.tr _ _ _ q704 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
   have q706 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q697 q705)
   have q707 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q59 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q7 _)) q706
   have q708 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.9) _ _ _ q707 (HeckeWeil.Money.NormLemma.rr q61)
   have q709 := HeckeWeil.Money.Translate.yes _ _ q708 (@And.left _ _ (@R_bounds u))
   have q710 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q59 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q7 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
   have q711 := HeckeWeil.Money.NormLemma.tr _ _ _ q710 (HeckeWeil.Money.NormLemma.rpnat q59 4999)
   have q712 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q7 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q711
   have q713 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q712
   have q714 := HeckeWeil.Money.NormLemma.tr _ _ _ q713 (HeckeWeil.Money.NormLemma.ticomm q5 q96)
   have q715 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q714
   have q716 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q715
   have q717 := HeckeWeil.Money.Translate.yes _ _ q716 (@And.right _ _ (@seedGrid_boundsV u))
   have q718 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
   have q719 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q722 := fun (q1 : (¬q6 / h u ≤ seedErrV u ^ 2 :)) => have q685 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q670 q684) q1 :); have q686 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.DB.evenNN q102 1) (HeckeWeil.Money.refuteLe _ _ q685) :); have q687 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q663 q686) :); have q720 := (HeckeWeil.Money.protectCut _ q562
     (HeckeWeil.Money.protectCut _ q590) q623 q636 q648 q50 q658 q687 q693 (HeckeWeil.Money.DB.rpLog _ _ _ q43 q44) (HeckeWeil.Money.DB.mulLogP _ _ q686) (HeckeWeil.Money.protectCut _ q663 q686) q694
     (HeckeWeil.Money.DB.rpQ _ 0 99999999 q695) (HeckeWeil.Money.DB.logPosLe _ _ q690 q692) q690 q696 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
     (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q695 q709 q717 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q4 q97 q4 q714 (HeckeWeil.Money.NormLemma.rr q4))
     (@And.left _ _ (@seedGrid_boundsV u))) (HeckeWeil.Money.refuteLe _ _ q685) q718 (@Real.log_exp _) q719 (HeckeWeil.Money.DB.powLog q59 5000) (Real.log_inv q5) (Real.log_inv q7) (HeckeWeil.Money.DB.powLog q102 2) (Real.log_inv q101) :);
     have q721 := (HeckeWeil.Money.protectCut _ q57 (HeckeWeil.Money.relax _ _ q720) :); (HeckeWeil.Money.badPair _ _ q51 q721 :)
   exact Classical.byContradiction q722)

/-- Rank error for torsion tests. -/
def torFluxV := 1 / u.L ^ 30

/-- Radius for torsion test with multiplicity bound `b`. -/
def torRadiusV (b : ℝ) := 1 / ((u.R:ℝ) * b * u.L ^ 400)

/-- Rank error for ordinary formal tests. -/
def fluxV := 1 / u.P ^ (160 * A)

def radiusV := 1 / u.P ^ (2000 * A)

/-- Torsion-test localization parameters for width `w`. -/
def LocFitsV (w : ℝ) (d : ℕ) (a R : ℝ) : Prop :=
  d < u.D ∧ 0 ≤ w ∧ u.L ^ 2000 / d ≤ R ∧
    10*w ≤ a * u.L ^ 3500

variable {s : ℝ}

set_option maxHeartbeats 4000000 in
lemma seed_fitsV (hs : 0 < s) :
    LocFitsV u (widthV u s) (seedGridV u) (seedScaleV u s) (torRadiusV u 1) := by
  unfold LocFitsV
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Param.r u.base)
   let q3 := Real.log q2
   let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
   let q5 := q4 ^ 5000
   let q6 := Real.log q5
   let q7 : ℝ := Nat.cast (R u)
   let q8 := q5 * q7
   let q9 := Real.log q8
   let q10 := HeckeWeil.Money.scale 887296 q9
   have q11 := HeckeWeil.Money.payLeft _ _ _ q10 _ (HeckeWeil.Money.payLeaf 0 887296 q6)
   let q12 := HeckeWeil.Money.NormLemma.qp 1 0 * q8
   let q13 := Real.log q12
   let q14 := HeckeWeil.Money.scale 887296 q13
   let q15 := P u ^ 200000000
   let q16 := Real.log q15
   let q17 := q14 + (HeckeWeil.Money.scale 887296 q16 + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q18 : ℝ := Nat.cast u.base.t
   let q19 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q18
   let q20 := Real.log q19
   let q21 := HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 q20
   let q22 := Real.log q18
   let q23 := HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 q22
   let q24 := q23 + HeckeWeil.Money.scale 177459200000000 (Real.log (q2 ^ 100))
   let q25 := q21 + q24
   let q26 := q25 + (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4436480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q27 := HeckeWeil.Money.payLeft _ _ _ q26 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q11)
   let q28 := HeckeWeil.Money.scale 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000006038623660487689114504487698638365703365481313047937024 1 + HeckeWeil.Money.scale 17745920000000000 q3
   let q29 := Real.log q7
   let q30 := HeckeWeil.Money.scale 887296 q29
   let q31 := Real.log (P u)
   let q32 := q30 + (HeckeWeil.Money.scale 177459200000000 q31 + HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q33 := q28 + q32
   let q34 := Real.log q3
   let q35 := HeckeWeil.Money.scale 6038623660487689114504487698638365703365481313047937024 q34
   let q36 := Real.log q4
   let q37 := HeckeWeil.Money.scale 4436480000 q36 + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q38 := q35 + q37
   let q39 := q33 + (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936689336320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 (Real.log 1) + q38)
   have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936689336320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 4436480000 q37 _ q35 q36 (@HeckeWeil.Money.payLeft 4436480000 _ _ _ q36 (@HeckeWeil.Money.payLeaf 4436480000 4436480000 q36)))
   let q41 := HeckeWeil.Money.scale 0 q6 + q10
   let q42 := q41 + q17 + q26
   have q43 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q40)
   let q44 := HeckeWeil.Money.scale 8872960000 q36
   let q45 := q35 + (q44 + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q46 := HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936689336320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 (Real.log 1) + q45
   let q47 := q33 + q46 + q42
   have q48 := HeckeWeil.Money.payScale 887296 5000 (q39 + q42) q47 q36 q43
   have q49 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q39 _ q27) q48 (@HeckeWeil.Money.weakenEq q6 _ (@HeckeWeil.Money.DB.powLog q4 5000))
   have q50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 177459200000000 q31)
   have q51 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q50)
   have q52 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q51)
   let q53 := HeckeWeil.Money.scale 0 q31 + HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q54 := q30 + q53
   let q55 := q28 + q54 + q46
   have q56 := HeckeWeil.Money.payScale 887296 200000000 (q55 + q42) q47 q31 q52
   have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 887296 887296 q16)
   have q58 := HeckeWeil.Money.payRight _ _ _ q41 _ (HeckeWeil.Money.payRight _ _ _ q14 _ q57)
   have q59 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q58)
   have q60 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (P u) 200000000)
   have q61 := HeckeWeil.Money.stepLL _ _ _ q49 (HeckeWeil.Money.payLe _ _ _ _ _ _ q56 q59 q60)
   have q62 := HeckeWeil.Money.payLeft _ _ _ q46 _ (@HeckeWeil.Money.payLeft 17745920000000000 _ q28 q54 q3 (@HeckeWeil.Money.payRight 17745920000000000 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 17745920000000000 q3)))
   let q63 := HeckeWeil.Money.scale 1774592 q16
   let q64 := q63 + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q65 := q41 + (q14 + q64)
   let q66 := q65 + q26
   let q67 := HeckeWeil.Money.scale 0 q3
   let q68 := HeckeWeil.Money.scale 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000006038623660487689114504487698638365703365481313047937024 1 + q67 + q54 + q46
   have q69 := HeckeWeil.Money.payScale 177459200000000 100 (q68 + q66) (q55 + q66) q3 (HeckeWeil.Money.payLeft _ _ _ q66 _ q62)
   have q70 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4436480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 177459200000000 q24 _ q21 _ (@HeckeWeil.Money.payRight 177459200000000 _ _ q23 _
     (@HeckeWeil.Money.payLeaf 177459200000000 177459200000000 _)))
   have q71 := HeckeWeil.Money.payRight _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q65 _ q70)
   have q72 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q2 100)
   have q73 := HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481313047937024 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q74 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q73)
   let q75 := HeckeWeil.Money.scale 354918400000000 (Real.log (q2 ^ 100))
   let q76 := q23 + q75
   let q77 := q21 + q76
   let q78 := q65 + (q77 + (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4436480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q79 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q74)
   let q80 := HeckeWeil.Money.scale 6038623660487689114504487698638365703365481313047937024 1 + q67
   let q81 := q80 + q54
   let q82 := q81 + q46
   let q83 := q82 + q78
   have q84 := HeckeWeil.Money.payScale 6038623660487689114504487698638365703365481308611457024 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q83 (q68 + q78) 1 q79
   have q85 := HeckeWeil.Money.payRight _ _ _ q80 _ (@HeckeWeil.Money.payRight 6038623660487689114504487698638365703365481308611457024 q53 _ q30 _ (@HeckeWeil.Money.payRight 6038623660487689114504487698638365703365481308611457024 _ _ _ _
     (@HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481308611457024 6038623660487689114504487698638365703365481308611457024 _)))
   have q86 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q85)
   have q87 := HeckeWeil.Money.payScale 6038623660487689114504487698638365703365481308611457024 1 q83 (q80 + (q30 + (HeckeWeil.Money.scale 0 q31 + HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q46 + q78)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q86
   have q88 := HeckeWeil.Money.payLe _ _ _ _ _ _ q84 q87 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q89 := HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481308611457024 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q90 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q89
   have q91 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q90)
   have q92 := HeckeWeil.Money.payLe _ _ _ _ _ _ q86 (HeckeWeil.Money.payRight _ _ _ q82 _ q91) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q93 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q69 q71 q72) (HeckeWeil.Money.stepLL _ _ _ q88 q92)
   have q94 := HeckeWeil.Money.payLeaf 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 6038623660487689114504487698638365703365481304174977024
     (Real.log 1)
   have q95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936689336320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q94
   have q96 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q95)
   let q97 := q65 + (q77 + (HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4436480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q98 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 6038623660487689114504487698638365703365481304174977024 _) (HeckeWeil.Money.payLeft _ _ _ q97 _ q96) (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q99 := HeckeWeil.Money.payLeaf 0 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q100 := HeckeWeil.Money.payRight _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q99)
   have q101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936689336320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809893898306906
     (Real.log 1)) _ q100
   have q102 := HeckeWeil.Money.payLeft _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q101)
   have q103 := HeckeWeil.Money.payLeaf 4436480000 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q104 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q103
   have q105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q104
   have q106 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q105)
   let q107 := q35 + (q44 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q108 := q81 + (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936689336320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809893898306906
     (Real.log 1) + q107)
   let q109 := q77 + (HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q110 := q65 + q109
   let q111 := q108 + q110
   have q112 := HeckeWeil.Money.payScale 4436480000 1 (q108 + q97) q111 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q108 _ q106)
   have q113 := HeckeWeil.Money.payLeaf 4436480000 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8872960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q113
   have q115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q114
   have q116 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q115)
   have q117 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q112 (HeckeWeil.Money.payRight _ _ _ q108 _ q116)
   have q118 := HeckeWeil.Money.payLe _ _ _ _ _ _ q102 q117 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q119 := HeckeWeil.Money.payLeaf 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936689336320000 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809893898306906
     (Real.log 1)) _ q119
   have q121 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q120)
   have q122 := HeckeWeil.Money.payScale 4436480000 2 q111
     (q81 + (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698209280000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809893898306906
     (Real.log 1) + q107) + q110) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q110 _ q121)
   have q123 := HeckeWeil.Money.payLeaf 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809893898306906 4436480000 (Real.log 1)
   have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698209280000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q123
   have q125 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q124)
   have q126 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q122 (HeckeWeil.Money.payLeft _ _ _ q110 _ q125)
   have q127 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q108 _ q116) q126 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q128 := HeckeWeil.Money.stepLL _ _ _ q98 (HeckeWeil.Money.stepLL _ _ _ q118 q127)
   have q129 := HeckeWeil.Money.payLeft _ _ _ q109 _ (@HeckeWeil.Money.payRight 887296 _ _ q41 q13 (@HeckeWeil.Money.payLeft 887296 _ q14 q64 q13 (@HeckeWeil.Money.payLeaf 0 887296 q13)))
   have q130 := HeckeWeil.Money.payRight _ _ _ (q81 + (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698209280000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906
     (Real.log 1) + q107)) _ q129
   have q131 := HeckeWeil.Money.payLeaf 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698209280000 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906
     (Real.log 1)) _ q131
   have q133 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q132)
   let q134 := HeckeWeil.Money.scale 0 q13
   let q135 := q134 + q64
   have q136 := HeckeWeil.Money.payLeft _ _ _ (q41 + q135 + q109) _ q133
   have q137 := HeckeWeil.Money.payLeft _ _ _ q109 _ (@HeckeWeil.Money.payLeft 887296 q41 _ q135 q9 (@HeckeWeil.Money.payRight 887296 q10 _ _ q9 (@HeckeWeil.Money.payLeaf 887296 887296 q9)))
   let q138 := HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698210167296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906 (Real.log 1) + q107
   let q139 := q81 + q138
   have q140 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q136 (HeckeWeil.Money.payRight _ _ _ q139 _ q137)
   have q141 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q7)
   have q142 := HeckeWeil.Money.Translate.yes _ _ q141 (And.right (@And.right _ _ (@R_bounds u)))
   have q143 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q142
   have q144 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.rr q2)
   have q145 := HeckeWeil.Money.Translate.yes _ _ q144 (And.left (@And.right _ _ (@R_bounds u)))
   have q146 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q143 q145)
   have q147 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _
     (HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q2 99))
   have q148 := HeckeWeil.Money.Translate.r_le _ _ _ _ q147 (HeckeWeil.Money.NormLemma.rr (P u))
   have q149 := HeckeWeil.Money.Translate.yes _ _ q148 (@And.left _ _ (@P_bounds u))
   have q150 := HeckeWeil.Money.DB.evenPos _ 200000000 (HeckeWeil.Money.stepTL _ _ _ q146 q149)
   let q151 : ℝ := Nat.cast (D u)
   have q152 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
   have q153 := HeckeWeil.Money.NormLemma.tr _ _ _ q152 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999999)
   have q154 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) B) q153
   have q155 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q151) q154
   have q156 := HeckeWeil.Money.Translate.yes _ _ q155 (D_real u)
   have q157 := HeckeWeil.Money.stepTL _ _ _ q150 (HeckeWeil.Money.flipEq _ _ q156)
   let q158 : ℝ := Nat.cast (seedGridV u)
   have q159 := HeckeWeil.Money.Translate.n_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr q158) (HeckeWeil.Money.NormLemma.rr q151)
   have q161 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
   have q162 := HeckeWeil.Money.NormLemma.tr _ _ _ q161 (HeckeWeil.Money.NormLemma.rpnat q4 4999)
   let q163 := q3 * 100
   have q164 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q163 (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q162
   have q165 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q164
   have q166 := HeckeWeil.Money.NormLemma.tr _ _ _ q165 (HeckeWeil.Money.NormLemma.ticomm q7 q5)
   have q167 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q166
   have q168 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q158) q167
   have q169 := HeckeWeil.Money.Translate.yes _ _ q168 (@And.right _ _ (@seedGrid_boundsV u))
   have q172 := HeckeWeil.Money.payLeft _ _ _ q138 _ (@HeckeWeil.Money.payRight 887296 q54 _ q80 q29 (@HeckeWeil.Money.payLeft 887296 q30 _ q53 q29 (@HeckeWeil.Money.payLeaf 887296 887296 q29)))
   let q173 := HeckeWeil.Money.scale 887296 q6 + q10
   let q174 := q173 + q135
   let q175 := q174 + q109
   have q176 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 887296 _ _ q139 q6 (@HeckeWeil.Money.payLeft 887296 _ _ q109 q6 (@HeckeWeil.Money.payLeft 887296 q41 _ q135 q6 q11))) (HeckeWeil.Money.payLeft _ _ _ q175 _ q172)
   have q181 := fun (q177 : 0 < q12) => have q180 := (fun (q178 : q8 ≤ 0) => have q179 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q8) q178 :); (HeckeWeil.Money.absurdLe _ _ q179 q177 :) :);
     (HeckeWeil.Money.refuteLe _ _ q180 :)
   have q184 := HeckeWeil.Money.payLeaf 4436480000 4436480000 q36
   have q185 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q184
   have q186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698210167296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906 (Real.log 1)) _
     (HeckeWeil.Money.payRight _ _ _ q35 _ q185)
   let q187 := HeckeWeil.Money.scale 1774592 q29 + q53
   let q188 := q80 + q187
   have q189 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q188 _ q186)
   have q190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698210167296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 4436480000 _ q37 q35 _ (@HeckeWeil.Money.payRight 4436480000 _ _ _ _ q99))
   have q191 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q188 _ q190)
   have q192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698210167296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906 (Real.log 1)) _
     (@HeckeWeil.Money.payLeft 4436480000 q35 _ q37 q34 (@HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481313047937024 4436480000 q34))
   have q193 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q188 _ q192)
   have q199 := fun (q194 : 0 < q5) (q195 : 0 ≤ q4) => have q198 := (fun (q196 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 4999 q195 q196) q194 :); (HeckeWeil.Money.refuteLe _ _ q198 :)
   have q205 := fun (q200 : 0 < q8) (q201 : 0 ≤ q7) => have q204 := (fun (q202 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q202 q201) q200 :); (HeckeWeil.Money.refuteLe _ _ q204 :)
   have q206 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q7)
   let q209 := HeckeWeil.Money.scale 1 q4
   let q210 := HeckeWeil.Money.scale 100 q3
   let q215 := HeckeWeil.Money.scale 100 q29 + HeckeWeil.Money.scale 100 (Real.log 1)
   let q216 := q67 + q209 + q215
   let q217 := q210 + q209
   have q218 := HeckeWeil.Money.payScale 1 100 q216 (q217 + q215) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 q67 q210 q209 q3 (@HeckeWeil.Money.payLeaf 0 100 q3)))
   let q219 := HeckeWeil.Money.scale 2 q4
   let q220 := q67 + q219
   let q221 := q220 + q215
   have q222 := HeckeWeil.Money.payScale 1 1 q216 q221 q4 (@HeckeWeil.Money.payLeft 1 _ _ q215 q4 (@HeckeWeil.Money.payRight 1 q209 _ q67 q4 (@HeckeWeil.Money.payLeaf 1 1 q4)))
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q29) _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))
   have q227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 100 100 q29)
   have q228 := HeckeWeil.Money.payLeft _ _ _ q219 _ (HeckeWeil.Money.payLeaf 0 100 q3)
   have q229 := HeckeWeil.Money.payLeft 100 q220 (q210 + q219) q215 q3 q228
   have q235 := fun (q208 : q209 = q210) (q211 : Real.log 1 = 0) (q212 : Real.log 1 ≤ q29) (q213 : q29 ≤ q3) => have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q218 q222 (HeckeWeil.Money.flipEq _ _ q208) :);
     have q225 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 q221) (HeckeWeil.Money.payRight _ _ _ q220 _ q224) (HeckeWeil.Money.flipEq _ _ q211) :); have q226 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q220 _ q224) (@HeckeWeil.Money.payRight 100 q215 _ q220 q29 (@HeckeWeil.Money.payLeft 100 _ _ _ q29 (@HeckeWeil.Money.payLeaf 100 100 q29))) q212 :); have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q220 _ q227) q229 q213 :); have q234 := (fun (q214 : q4 < 0) => have q231 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q217 _ q215 q4 (@HeckeWeil.Money.payRight 1 q209 q219 q210 q4
     (@HeckeWeil.Money.payLeaf 1 1 q4))) (@HeckeWeil.Money.payZero 1 _) q214 :); have q232 := (HeckeWeil.Money.stepLT _ _ _ q226 (HeckeWeil.Money.stepLT _ _ _ q230 q231) :); have q233 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q223 q225) q232 :); (HeckeWeil.Money.crash _ q233 :) :); (HeckeWeil.Money.refuteLt _ _ q234 :)
   have q236 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q142
   have q237 := HeckeWeil.Money.protectCut _ q235 (HeckeWeil.Money.DB.mulScale 99 0 q3) Real.log_one q236 (HeckeWeil.Money.DB.logPosLe _ _ q143 q145)
   have q242 := HeckeWeil.Money.payRight _ _ _ q173 _ (@HeckeWeil.Money.payRight 6038623660487689114504487698638365703365481308611457024 _ q64 q134 _
     (@HeckeWeil.Money.payRight 6038623660487689114504487698638365703365481308611457024 _ _ q63 _
     (@HeckeWeil.Money.payLeaf 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999229728776389828567463924675592670970981613847281111872858 6038623660487689114504487698638365703365481308611457024 _)))
   let q243 := HeckeWeil.Money.scale 0 q22
   let q244 := q243 + q75
   have q245 := HeckeWeil.Money.payLeft _ _ _ (q21 + q244 + (HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q242
   let q246 := HeckeWeil.Money.scale 6038623660487689114504487698638365703365481317484417024 q34 + q37
   let q247 := q188 + (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936698210167296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906
     (Real.log 1) + q246)
   have q248 := HeckeWeil.Money.payLeaf 0 6038623660487689114504487698638365703365481308611457024 q22
   have q249 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q248)
   have q250 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q249
   have q251 := HeckeWeil.Money.payRight _ _ _ q247 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q250)
   have q252 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q247 _ q245) q251
   have q253 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 6038623660487689114504487698638365703365481308611457024 q21 _ q244 q20
     (@HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481308611457024 6038623660487689114504487698638365703365481308611457024 q20))
   let q254 := q173 + (q134 + (q63 + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999229728776389828567463924675592670970981613847281111872858 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q255 := HeckeWeil.Money.payRight _ _ _ q247 _ (HeckeWeil.Money.payRight _ _ _ q254 _ q253)
   let q257 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q18)
   let q259 := q4 ^ HeckeWeil.Money.NormLemma.qp 8 9
   have q264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q19) _ (HeckeWeil.Money.payLeaf 0 1 q257)
   let q265 := HeckeWeil.Money.scale 1 q29
   let q266 := HeckeWeil.Money.scale 1 q3
   let q267 := HeckeWeil.Money.scale 1 q259
   let q268 := q266 + q267
   have q269 := HeckeWeil.Money.payRight _ _ _ q268 _ (HeckeWeil.Money.payRight _ _ _ q265 _ q264)
   let q270 := HeckeWeil.Money.scale 0 q257
   have q271 := HeckeWeil.Money.payLeft _ _ _ q270 _ (HeckeWeil.Money.payLeaf 1 1 q19)
   have q272 := HeckeWeil.Money.payRight _ _ _ q268 _ (HeckeWeil.Money.payRight _ _ _ q265 _ q271)
   have q274 := HeckeWeil.Money.payRight _ _ _ q266 _ (HeckeWeil.Money.payLeaf 0 1 q259)
   let q275 := HeckeWeil.Money.scale 2 q19 + q270
   have q276 := HeckeWeil.Money.payLeft _ _ _ (q265 + q275) _ q274
   have q277 := HeckeWeil.Money.payLeft _ _ _ q275 _ (HeckeWeil.Money.payLeaf 1 1 q29)
   have q278 := HeckeWeil.Money.payRight 1 (q265 + q275) (HeckeWeil.Money.scale 2 q29 + q275) (q266 + HeckeWeil.Money.scale 0 q259) q29 q277
   have q286 := fun (q256 : q257 = q19) (q258 : q259 ≤ q29) (q260 : q29 ≤ q3) (q261 : 0 < q259) (q262 : q3 ≤ q257) => have q273 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q272 (HeckeWeil.Money.weakenEq _ _ q256) :);
     have q279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q278 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeft 1 q266 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3))) q260 :); have q280 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q276 q278 q258) q279 :); have q281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q268 _ _ q3 (@HeckeWeil.Money.payLeft 1 q266 _ q267 q3
     (@HeckeWeil.Money.payLeaf 1 1 q3))) q269 q262 :); have q285 := (fun (q263 : q19 ≤ 0) => have q282 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q19 _ (@HeckeWeil.Money.payRight 1 _ _ _ q19
     (HeckeWeil.Money.payRight _ _ _ q265 _ q271)) (@HeckeWeil.Money.payZero 1 _) q263) q281 :); have q283 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q259 (@HeckeWeil.Money.payZero 1 _)
     (@HeckeWeil.Money.payLeft 1 _ _ _ q259 (@HeckeWeil.Money.payRight 1 _ q267 _ q259 (HeckeWeil.Money.payLeaf 0 1 q259))) q261) q282 :); have q284 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q273 q280) q283 :);
     (HeckeWeil.Money.crash _ q284 :) :); (HeckeWeil.Money.refuteLe _ _ q285 :)
   have q287 := HeckeWeil.Money.NormLemma.ticomm q18 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q288 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q289 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q290 := (by norm_num : (@Eq ℝ (Nat.cast 9 / 10 ^ 1) (Nat.cast 9 * (10 ^ 1)⁻¹) :))
   have q291 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q292 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q293 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q294 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q292 q293
   have q295 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q291 q294)
   have q296 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q295) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q297 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q296
   have q298 := HeckeWeil.Money.NormLemma.tr _ _ _ q297 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
   have q299 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q290 q298)
   have q300 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q163 _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q299
   have q301 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.9) _ _ _ q300 (HeckeWeil.Money.NormLemma.rr q29)
   have q302 := HeckeWeil.Money.Translate.yes _ _ q301 (@And.left _ _ (@R_bounds u))
   have q304 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q18 q18
     (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q18)))
   have q305 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q304
   have q306 := HeckeWeil.Money.Translate.yes _ _ q305 (Param.r_eq u.base)
   have q307 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q143 q145) (HeckeWeil.Money.weakenEq _ _ q306)
   have q310 := HeckeWeil.Money.payLeaf 8873847296 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936689336320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q311 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906
     (Real.log 1)) _ q310
   have q312 := HeckeWeil.Money.payRight _ _ _ q188 _ (HeckeWeil.Money.payLeft _ _ _ q246 _ q311)
   let q313 := HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 q20
   let q314 := q313 + q244
   let q315 := q254 + (q314 + (HeckeWeil.Money.scale 12077247320975378229008975397276731406730962617222914048 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q316 := HeckeWeil.Money.scale 8873847296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906 (Real.log 1) + q246
   let q317 := q188 + q316 + q315
   have q318 := HeckeWeil.Money.payScale 8711228592740463235003588717020146715760936682936320000000000000000000000000000000000000000000000000871122859274046323500358871702014671576093668933632 10000 q317 (q247 + q315) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q315 _ q312)
   have q319 := HeckeWeil.Money.payLeft _ _ _ q316 _
     (@HeckeWeil.Money.payLeft 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000006038623660487689114504487698638365703365481313047937024 q80 _ q187 _
     (@HeckeWeil.Money.payLeft 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000006038623660487689114504487698638365703365481313047937024 _ _ q67 _
     (@HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481313047937024 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000006038623660487689114504487698638365703365481313047937024 _)))
   let q320 := HeckeWeil.Money.scale 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000012077247320975378229008975397276731406730962626095874048 1 + q67
   let q321 := q320 + q187 + q316
   have q322 := HeckeWeil.Money.payScale 8711228592740463235003588717020146715760936682936320000000000000000000000000000000000000000000000000871122859274046323500358871702014671576093668933632 6932 q317 (q321 + q315) 1
     (HeckeWeil.Money.payLeft _ _ _ q315 _ q319)
   have q323 := HeckeWeil.Money.payLt _ _ _ _ _ _ q318 q322 HeckeWeil.Money.LogConst.upper
   have q325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8872960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q89
   have q326 := HeckeWeil.Money.payRight _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q314 _ q325)
   have q327 := HeckeWeil.Money.payRight _ _ _ q313 _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q248)
   have q328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q327
   have q329 := HeckeWeil.Money.payRight _ _ _ q321 _ (HeckeWeil.Money.payRight _ _ _ q254 _ q328)
   have q330 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q331 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q330
   have q332 := HeckeWeil.Money.NormLemma.tr _ _ _ q331 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q333 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q332
   have q334 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q333) (HeckeWeil.Money.NormLemma.rr q18)
   have q335 := HeckeWeil.Money.Translate.yes _ _ q334 (Param.t_big u.base)
   have q336 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q335
   have q337 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q321 _ q326) q329 q336
   have q338 := HeckeWeil.Money.payLeft _ _ _ q53 _ (HeckeWeil.Money.payLeaf 887296 887296 q29)
   have q339 := HeckeWeil.Money.payLeft 887296 (q320 + q54) (q320 + q187) q316 q29 (HeckeWeil.Money.payRight _ _ _ q320 _ q338)
   let q340 := q254 + (q313 + q76 + (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000012077247320975378229008975397276731406730962626095874048 1) _
     (HeckeWeil.Money.payLeaf 0 887296 q3)
   have q342 := HeckeWeil.Money.payLeft _ _ _ q316 _ (HeckeWeil.Money.payLeft _ _ _ q54 _ q341)
   have q343 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q339) (HeckeWeil.Money.payLeft _ _ _ q340 _ q342) (HeckeWeil.Money.DB.logPosLe _ _ q143 q145)
   have q344 := HeckeWeil.Money.payRight _ _ _ q313 _ (@HeckeWeil.Money.payRight 177459200000000 _ q75 q23 _ (@HeckeWeil.Money.payLeaf 177459200000000 177459200000000 _))
   have q345 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q344
   let q346 := HeckeWeil.Money.scale 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000012077247320975378229008975397276731406730962626095874048 1 + HeckeWeil.Money.scale 887296 q3
   have q347 := HeckeWeil.Money.payRight _ _ _ (q346 + q54 + q316) _ (HeckeWeil.Money.payRight _ _ _ q254 _ q345)
   have q348 := HeckeWeil.Money.payLe _ _ _ _ _ _ q347 (@HeckeWeil.Money.payLeft 177459200000000 _ _ _ q31 (@HeckeWeil.Money.payLeft 177459200000000 _ _ q316 q31 (@HeckeWeil.Money.payRight 177459200000000 q54 q32 q346 q31
     (HeckeWeil.Money.payRight _ _ _ q30 _ q50)))) (HeckeWeil.Money.DB.logPosLe _ _ q146 q149)
   have q349 := HeckeWeil.Money.stepLL _ _ _ q337 (HeckeWeil.Money.stepLL _ _ _ q343 q348)
   have q350 := HeckeWeil.Money.payLeaf 0 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999229728776389828567463924675592670970981613847281111872858 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q351 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q63 _ q350)
   let q352 := q313 + q24 + (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q353 := HeckeWeil.Money.payLeft _ _ _ q352 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q351)
   let q354 := q346 + q32
   have q355 := HeckeWeil.Money.payRight _ _ _ (q354 + q316) _ q353
   have q356 := HeckeWeil.Money.payLeaf 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999241806023710803945692933650989947702388344809898334786906 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999229728776389828567463924675592670970981613847281111872858
     (Real.log 1)
   have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8873847296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q356
   have q358 := HeckeWeil.Money.payRight _ _ _ q354 _ (HeckeWeil.Money.payLeft _ _ _ q246 _ q357)
   let q359 := q173 + (q134 + (q63 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q360 := HeckeWeil.Money.payLeft _ _ _ (q359 + q352) _ q358
   have q361 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q367 := fun (q362 : 0 < q19) (q363 : 0 ≤ q18) => have q366 := (fun (q364 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q364 q363) q362 :);
     (HeckeWeil.Money.refuteLe _ _ q366 :)
   have q368 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q18)
   have q377 := fun (q369 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q370 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q372 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q369 :);
     have q373 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q370 :); have q376 := (fun (q371 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q374 := (HeckeWeil.Money.stepTL _ _ _ q373
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q371) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q372 q374) :) :); (HeckeWeil.Money.refuteLe _ _ q376 :)
   have q378 := HeckeWeil.Money.protectCut _ q377 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q380 := HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481308611457024 6038623660487689114504487698638365703365481308611457024 q20
   have q381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q380)
   have q382 := HeckeWeil.Money.payRight _ _ _ (q354 + (HeckeWeil.Money.scale 8873847296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571854809264700071774340402934315218733658726399999999999999999999999999999999999999999999998471534800100632513156858326582618673369958657179446659764
     (Real.log 1) + q246)) _ (HeckeWeil.Money.payRight _ _ _ q359 _ q381)
   have q383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8873847296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571854809264700071774340402934315218733658726399999999999999999999999999999999999999999999998471534800100632513156858326582618673369958657179446659764 (Real.log 1)) _
     (@HeckeWeil.Money.payLeft 6038623660487689114504487698638365703365481308611457024 _ _ q37 q34
     (@HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481317484417024 6038623660487689114504487698638365703365481308611457024 q34))
   let q384 := q25 + (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 8872960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4436480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q385 := q359 + q384
   have q386 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q354 _ q383)
   have q390 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q257) _ (HeckeWeil.Money.payLeaf 0 1 q19)
   have q391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q19) _ (HeckeWeil.Money.payLeaf 1 1 q257)
   have q396 := fun (q387 : q257 = q19) (q388 : q257 ≤ q3) => have q392 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q266 _ q390) (HeckeWeil.Money.payRight _ _ _ q266 _ q391) (HeckeWeil.Money.flipEq _ _ q387) :);
     have q395 := (fun (q389 : q3 < q19) => have q393 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q257 q3 (HeckeWeil.Money.payRight _ _ _ q266 _ q391) (@HeckeWeil.Money.payLeft 1 q266 _ _ q3
     (@HeckeWeil.Money.payLeaf 1 1 q3)) q388) (@HeckeWeil.Money.payLt 0 _ _ _ q3 q19 (@HeckeWeil.Money.payLeft 1 q266 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) (HeckeWeil.Money.payRight _ _ _ q266 _ q390) q389) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q392 q393) :) :); (HeckeWeil.Money.refuteLt _ _ q395 :)
   have q397 := HeckeWeil.Money.DB.rpPos _ q18 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q398 := HeckeWeil.Money.DB.logPosLe _ _ q397 (HeckeWeil.Money.flipEq _ _ q306)
   have q399 := HeckeWeil.Money.protectCut _ q396 (HeckeWeil.Money.DB.rpLog _ _ _ q287 q288) q398
   have q401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 772943828542424206656574425425710810030781608079009786368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571854809264700071774340402934315218733658726399999999999999999999999999999999999999999999998471534800100632513156858326582618673369958657179446659764 (Real.log 1)) _
     (@HeckeWeil.Money.payLeft 6038623660487689114504487698638365703365481313047937024 q35 _ q37 q34
     (@HeckeWeil.Money.payLeaf 6038623660487689114504487698638365703365481313047937024 6038623660487689114504487698638365703365481313047937024 q34))
   let q402 := HeckeWeil.Money.scale 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000006038623660487689114504487698638365703365481313047937024 1 + HeckeWeil.Money.scale 887296 q3 + q32
   have q403 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q402 _ q401)
   let q404 := HeckeWeil.Money.scale 12077247320975378229008975397276731406730962626095874048 q34 + q37
   let q405 := HeckeWeil.Money.scale 772943828542424206656574425425710810030781608079009786368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571854809264700071774340402934315218733658726399999999999999999999999999999999999999999999998471534800100632513156858326582618673369958657179446659764
     (Real.log 1) + q404
   have q406 := HeckeWeil.Money.payLeft _ _ _ q405 _ (@HeckeWeil.Money.payLeft 6038623660487689114504487698638365703365481313047937024 _ q346 q32 _ (@HeckeWeil.Money.payLeft 6038623660487689114504487698638365703365481313047937024 _ _ _ _
     (@HeckeWeil.Money.payLeaf 60386236604876891145044876986383657033654813086114570240000000000000000000000000000000000000000000006038623660487689114504487698638365703365481313047937024 6038623660487689114504487698638365703365481313047937024 _)))
   have q407 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q403 (HeckeWeil.Money.payLeft _ _ _ q385 _ q406)
   have q408 := HeckeWeil.Money.payLeaf 8873847296 772943828542424206656574425425710810030781608070135939072 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571854809264700071774340402934315218733658726399999999999999999999999999999999999999999999998471534800100632513156858326582618673369958657179446659764
     (Real.log 1)) _ q408
   have q410 := HeckeWeil.Money.payRight _ _ _ q354 _ (HeckeWeil.Money.payLeft _ _ _ q404 _ q409)
   let q411 := q354 + (HeckeWeil.Money.scale 8873847296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571854809264700071774340402934315218733658726399999999999999999999999999999999999999999999998471534800100632513156858326582618673369958657179446659764
     (Real.log 1) + q404) + q385
   have q412 := HeckeWeil.Money.payScale 6038623660487689114504487698638365703365481313047937024 128 q411 (q354 + q405 + q385) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q385 _ q410)
   have q413 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q407 (HeckeWeil.Money.payNeg _ _ _ _ q412)
   let q414 := HeckeWeil.Money.scale 772943828542424206656574425425710810030781608079009786368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571854809264700071774340402934315218733658726399999999999999999999999999999999999999999999998471534800100632513156858326582618673369958657179446659764 (Real.log 1) + q38
   have q415 := HeckeWeil.Money.payScale 17745919999112704 340282366920938463463374607431768211456 (q402 + q414 + q385) q411 (q34 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q413
   have q416 := HeckeWeil.Money.payLeft _ _ _ q414 _ (@HeckeWeil.Money.payLeft 17745919999112704 _ q28 q32 q3 (@HeckeWeil.Money.payRight 17745919999112704 _ _ _ q3 (@HeckeWeil.Money.payLeaf 887296 17745919999112704 q3)))
   have q421 := fun (q417 : 0 < q4) => have q420 := (fun (q418 : q3 ≤ 0) => have q419 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q3) q418 :); (HeckeWeil.Money.absurdLe _ _ q419 q417 :) :);
     (HeckeWeil.Money.refuteLe _ _ q420 :)
   have q427 := HeckeWeil.Money.payLeaf 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882
     (Real.log 1)
   have q428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 772943828542424206656574425425710810030781608079009786368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q427
   have q429 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q428)
   have q430 := HeckeWeil.Money.payLeaf 772943828542424206656574425425710810030781608079009786368 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q431 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882
     (Real.log 1)) _ q430
   have q432 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q431)
   let q433 := q33 + (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936668733116250 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 (Real.log 1) + q38)
   have q434 := HeckeWeil.Money.payScale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 1
     (q33 + (HeckeWeil.Money.scale 772943828542424206656574425425710810030781608079009786368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882
     (Real.log 1) + q38) + q385) (q433 + q385) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q385 _ q432)
   have q435 := HeckeWeil.Money.payRight _ _ _ q173 _
     (@HeckeWeil.Money.payRight 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 _ q64 q134 _
     (@HeckeWeil.Money.payRight 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 _ _ q63 _
     (@HeckeWeil.Money.payLeaf 0 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882 _)))
   have q436 := HeckeWeil.Money.payRight _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q384 _ q435)
   have q442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q446 := fun (q437 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q438 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q440 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q437 :); have q441 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q438 :); have q445 := (fun (q439 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q443 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q442 q439 :); have q444 := (HeckeWeil.Money.stepTT _ _ _ q440 (HeckeWeil.Money.stepTL _ _ _ q441 q443) :);
     (HeckeWeil.Money.crash _ q444 :) :); (HeckeWeil.Money.refuteLe _ _ q445 :)
   have q447 := HeckeWeil.Money.protectCut _ q446 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q448 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q361 1) HeckeWeil.Money.DB.onePos q447
   have q449 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q429) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q434 q436) q448
   have q450 := HeckeWeil.Money.payRight _ _ _ q433 _ (@HeckeWeil.Money.payLeft 887296 _ q174 q384 q16 (@HeckeWeil.Money.payRight 887296 _ q135 q173 q16 (@HeckeWeil.Money.payRight 887296 _ q64 q134 q16 q57)))
   have q451 := HeckeWeil.Money.payLeft _ _ _ q384 _ (@HeckeWeil.Money.payRight 887296 _ q17 q173 q13 (@HeckeWeil.Money.payLeft 887296 q134 q14 _ q13 (@HeckeWeil.Money.payLeaf 0 887296 q13)))
   let q456 := HeckeWeil.Money.scale 1 q12
   have q457 := HeckeWeil.Money.payRight _ _ _ q456 _ (HeckeWeil.Money.payLeaf 0 1 q15)
   let q458 := HeckeWeil.Money.scale 1 q158 + HeckeWeil.Money.scale 1 q151
   have q459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q158) _ (HeckeWeil.Money.payLeaf 1 1 q151)
   have q460 := HeckeWeil.Money.payLeft _ _ _ (q456 + HeckeWeil.Money.scale 0 q15) _ q459
   have q463 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q15) _ (HeckeWeil.Money.payLeaf 0 1 q12)
   let q464 := HeckeWeil.Money.scale 2 q158 + HeckeWeil.Money.scale 1 q151
   let q465 := HeckeWeil.Money.scale 0 q12
   have q466 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payLeaf 0 1 q15)
   have q468 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q151) _ (HeckeWeil.Money.payLeaf 1 1 q158)
   have q469 := HeckeWeil.Money.payLeft _ _ _ (q465 + HeckeWeil.Money.scale 1 q15) _ q468
   have q470 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q15) _ (HeckeWeil.Money.payLeaf 0 1 q12)
   have q471 := HeckeWeil.Money.payRight 1 (q465 + HeckeWeil.Money.scale 1 q15) (q456 + HeckeWeil.Money.scale 1 q15) q458 q12 q470
   have q475 := fun (q452 : q151 = q15) (q453 : q151 ≤ q158) (q454 : q158 ≤ q12) => have q461 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q458 _ q457) q460 (HeckeWeil.Money.flipEq _ _ q452) :);
     have q462 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q460 (@HeckeWeil.Money.payLeft 1 q458 _ _ q158 (@HeckeWeil.Money.payLeft 1 _ _ _ q158 (@HeckeWeil.Money.payLeaf 1 1 q158))) q453 :); have q474 := (fun (q455 : q12 < q15) =>
     have q467 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q464 _ q463) (HeckeWeil.Money.payRight _ _ _ q464 _ q466) q455 :); have q472 := (HeckeWeil.Money.stepTL _ _ _ q467
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q469 q471 q454) :); have q473 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q461 q462) q472 :); (HeckeWeil.Money.crash _ q473 :) :); (HeckeWeil.Money.refuteLt _ _ q474 :)
   have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6038623660487689114504487698638365703365481308611457024 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q104
   let q479 := q173 + q17
   have q480 := HeckeWeil.Money.payRight _ _ _ q479 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q478)
   let q481 := q479 + q26
   let q482 := q433 + q481
   have q483 := HeckeWeil.Money.payScale 1083125 4096 q482 (q433 + (q479 + q384)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q433 _ q480)
   have q484 := HeckeWeil.Money.payLeaf 87112285927404632350035887170201467157609366829363200000000000000000000000000000000000000000000000008711228592740463235003588717020146715760936668733116250 20603203750 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q485 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285927404632350035887170201467157609366829363199999999999999999999999999999999999999999999999235767400050316256578429163291309336684979328589723329882
     (Real.log 1)) _ q484
   have q486 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q485)
   have q487 := HeckeWeil.Money.payScale 1083125 19022 q482 (q39 + q481) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q481 _ q486)
   have q488 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q493 := fun (q1 : ¬seedGridV u < D u) => have q160 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q159 q1) :); have q170 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q157 q160) q169 :);
     have q171 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q170) :); have q182 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q181 q170) :); have q183 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q139 _ q137) q176 (HeckeWeil.Money.weakenEq _ _ q182) :); have q207 := (HeckeWeil.Money.protectCut _ q205 (HeckeWeil.Money.protectCut _ q181 q170) q206 :); have q238 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q199 q207 q237) :); have q239 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q189 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q191 q193) (HeckeWeil.Money.weakenEq _ _ q238) :); have q240 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q130 q140 q171) (HeckeWeil.Money.stepLL _ _ _ q183 q239) :); have q241 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q61 q93) (HeckeWeil.Money.stepLL _ _ _ q128 q240) :);
     have q303 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9) (HeckeWeil.Money.protectCut _ q199 q207 q237) :); have q308 := (HeckeWeil.Money.protectCut _ q286 (HeckeWeil.Money.DB.rpLog _ _ _ q287 q288) q302
     (HeckeWeil.Money.DB.logPosLe _ _ q143 q145) q303 q307 :); have q309 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q308) :); have q324 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q252 q255 q309) q323 :); have q379 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q361 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q367 q308 q368) q378 :);
     have q400 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q19) _ _ _ (HeckeWeil.Money.Bridge.right q3) q308 q399 :); have q422 := (HeckeWeil.Money.protectCut _ q421 (HeckeWeil.Money.protectCut _ q199 q207 q237) :);
     have q423 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q3) 128 q422 :); have q424 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q415 (HeckeWeil.Money.payLeft _ _ _ q385 _ q416) q423 :);
     have q425 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q382 q386 q400) q424 :); have q426 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q355 q360 q379) q425 :);
     have q476 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q15) _ _ _ (HeckeWeil.Money.Bridge.right q12) q150 (HeckeWeil.Money.protectCut _ q475 q156 q160 q169) :);
     have q477 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q450 (HeckeWeil.Money.payRight _ _ _ q433 _ q451) q476 :); have q489 := (HeckeWeil.Money.stepLL _ _ _ q477 (HeckeWeil.Money.payLe _ _ _ _ _ _ q483 q487 q488) :);
     have q490 := (HeckeWeil.Money.stepTT _ _ _ q426 (HeckeWeil.Money.stepTL _ _ _ q449 q489) :); have q491 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q324 q349) q490 :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q241 q491) :)
   let q496 := q4 ^ 2000
   let q497 := q496 * s
   have q502 := fun (q495 : q497 < 0) (q498 : 0 ≤ q496) => have q501 := (fun (q499 : 0 ≤ s) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q498 q499) q495 :); (HeckeWeil.Money.refuteLe _ _ q501 :)
   have q503 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q163 _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q504 := HeckeWeil.Money.NormLemma.tr _ _ _ q503 (HeckeWeil.Money.NormLemma.rpnat q4 1999)
   have q505 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q163 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2000) q504
   have q506 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q505
   have q507 := HeckeWeil.Money.NormLemma.tr _ _ _ q506 (HeckeWeil.Money.NormLemma.ticomm s q496)
   have q508 := HeckeWeil.Money.Translate.r_le _ (widthV u s) _ _ (HeckeWeil.Money.NormLemma.rr 0) q507
   have q512 := fun (q494 : ¬0 ≤ widthV u s) => have q509 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q508 q494) :); have q510 := (HeckeWeil.Money.protectCut _ q502 q509 (HeckeWeil.Money.DB.evenNN q4 1000) :);
     (HeckeWeil.Money.badPair _ _ q510 (HeckeWeil.Money.relax _ _ hs) :)
   let q514 := q4 ^ 400
   let q515 := Real.log q514
   let q516 := q514 * q7
   let q517 := Real.log q516
   let q518 := HeckeWeil.Money.scale 20480 q517
   let q519 := Real.log q516⁻¹
   let q520 := q518 + HeckeWeil.Money.scale 20480 q519
   have q521 := HeckeWeil.Money.payLeft _ _ _ q520 _ (HeckeWeil.Money.payLeaf 0 20480 q515)
   let q522 := HeckeWeil.Money.scale 581632000 q36 + HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q523 := HeckeWeil.Money.scale 20480 q29
   let q524 := HeckeWeil.Money.scale 16997076413148 1 + q523
   let q525 := HeckeWeil.Money.scale 532480000 q34
   let q526 := q524 + (HeckeWeil.Money.scale 24523267080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q525)
   have q527 := HeckeWeil.Money.payRight _ _ _ q526 _ (HeckeWeil.Money.payRight _ _ _ q522 _ q521)
   let q528 := q158⁻¹
   let q529 := Real.log q528
   let q530 := Real.log q158
   let q531 := Real.log q496
   let q532 := HeckeWeil.Money.scale 20480 q531
   let q533 := q528 * q496
   let q534 := Real.log q533
   let q535 := HeckeWeil.Money.scale 20480 q534
   let q536 := q532 + q535
   let q537 := HeckeWeil.Money.scale 20480 q6
   let q538 := HeckeWeil.Money.scale 20480 q9
   let q539 := Real.log q259
   let q540 := HeckeWeil.Money.scale 532480000 q539
   let q541 := Real.log q29
   let q542 := HeckeWeil.Money.scale 532480000 q541
   let q543 := q542 + HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   let q544 := q540 + q543
   let q545 := q537 + q538 + q544
   let q546 := HeckeWeil.Money.scale 20480 q529 + HeckeWeil.Money.scale 20480 q530 + q536 + q545
   have q547 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 581632000 8192000 q36)
   let q548 := HeckeWeil.Money.scale 0 q515
   let q549 := q548 + q520
   have q550 := HeckeWeil.Money.payRight _ _ _ q526 _ (HeckeWeil.Money.payLeft _ _ _ q549 _ q547)
   let q551 := HeckeWeil.Money.scale 589824000 q36 + HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q552 := HeckeWeil.Money.payScale 20480 400 (q526 + (q522 + q549) + q546) (q526 + (q551 + q549) + q546) q36 (HeckeWeil.Money.payLeft _ _ _ q546 _ q550)
   have q553 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q546 _ q527) q552 (@HeckeWeil.Money.weakenEq q515 _ (@HeckeWeil.Money.DB.powLog q4 400))
   have q554 := HeckeWeil.Money.payRight _ _ _ q551 _ (@HeckeWeil.Money.payRight 20480 q520 _ q548 q517 (@HeckeWeil.Money.payLeft 20480 q518 _ _ q517 (@HeckeWeil.Money.payLeaf 20480 20480 q517)))
   have q555 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payRight _ _ _ q526 _ q554)
   let q556 := HeckeWeil.Money.scale 40960 q517
   have q557 := HeckeWeil.Money.payRight _ _ _ q556 _ (HeckeWeil.Money.payLeaf 20480 20480 q519)
   have q558 := HeckeWeil.Money.payRight _ _ _ q551 _ (HeckeWeil.Money.payRight _ _ _ q548 _ q557)
   have q559 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payRight _ _ _ q526 _ q558)
   have q560 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q555) q559 (@HeckeWeil.Money.flipEq q519 _ (@Real.log_inv q516))
   have q561 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480 q530) _ (HeckeWeil.Money.payLeaf 0 20480 q529)
   have q562 := HeckeWeil.Money.payLeft _ _ _ q545 _ (HeckeWeil.Money.payLeft _ _ _ q536 _ q561)
   let q563 := HeckeWeil.Money.scale 40960 q519
   let q564 := q548 + (q556 + q563)
   let q565 := q526 + (q551 + q564)
   have q566 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q529) _ (HeckeWeil.Money.payLeaf 0 20480 q530)
   have q567 := HeckeWeil.Money.payLeft _ _ _ q545 _ (HeckeWeil.Money.payLeft _ _ _ q536 _ q566)
   have q568 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q565 _ q567)
   have q569 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q565 _ q562) q568 (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q158))
   let q570 := HeckeWeil.Money.scale 0 q530
   let q571 := HeckeWeil.Money.scale 0 q529 + q570
   have q572 := HeckeWeil.Money.payRight _ _ _ q571 _ (@HeckeWeil.Money.payLeft 20480 _ q532 q535 q531 (@HeckeWeil.Money.payLeaf 0 20480 q531))
   have q573 := HeckeWeil.Money.payRight _ _ _ q565 _ (HeckeWeil.Money.payLeft _ _ _ q545 _ q572)
   have q574 := HeckeWeil.Money.payRight _ _ _ q526 _ (@HeckeWeil.Money.payLeft 40960000 q551 _ q564 q36 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q36 (@HeckeWeil.Money.payLeaf 589824000 40960000 q36)))
   let q575 := HeckeWeil.Money.scale 0 q531
   let q576 := q571 + (q575 + q535)
   let q577 := q576 + q545
   let q578 := q526 + (HeckeWeil.Money.scale 630784000 q36 + HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q564) + q577
   have q579 := HeckeWeil.Money.payScale 20480 2000 (q565 + q577) q578 q36 (HeckeWeil.Money.payLeft _ _ _ q577 _ q574)
   have q580 := HeckeWeil.Money.payLe _ _ _ _ _ _ q573 q579 (@HeckeWeil.Money.weakenEq q531 _ (@HeckeWeil.Money.DB.powLog q4 2000))
   have q581 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q553 q560) (HeckeWeil.Money.stepLL _ _ _ q569 q580)
   have q582 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 528384000 102400000 q36)
   have q583 := HeckeWeil.Money.payRight _ _ _ q526 _ (HeckeWeil.Money.payLeft _ _ _ q564 _ q582)
   let q584 := HeckeWeil.Money.scale 528384000 q36
   let q585 := q584 + HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q564
   let q586 := q526 + q585
   have q587 := HeckeWeil.Money.payScale 20480 5000 (q586 + q577) q578 q36 (HeckeWeil.Money.payLeft _ _ _ q577 _ q583)
   have q588 := HeckeWeil.Money.payRight _ _ _ q576 _ (@HeckeWeil.Money.payLeft 20480 _ _ q544 q6 (@HeckeWeil.Money.payLeft 20480 q537 _ q538 q6 (@HeckeWeil.Money.payLeaf 20480 20480 q6)))
   have q589 := HeckeWeil.Money.payLe _ _ _ _ _ _ q587 (HeckeWeil.Money.payRight _ _ _ q586 _ q588) (@HeckeWeil.Money.flipEq q6 _ (@HeckeWeil.Money.DB.powLog q4 5000))
   have q590 := HeckeWeil.Money.payLeaf 24522202120000 1064960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q591 := HeckeWeil.Money.payRight _ _ _ q524 _ (HeckeWeil.Money.payLeft _ _ _ q525 _ q590)
   let q592 := HeckeWeil.Money.scale 40960 q6 + q538
   let q593 := q542 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   let q594 := q540 + q593
   let q595 := q592 + q594
   let q596 := q576 + q595
   have q597 := HeckeWeil.Money.payLeft _ _ _ q596 _ (HeckeWeil.Money.payLeft _ _ _ q585 _ q591)
   let q598 := HeckeWeil.Money.scale 24522202120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q525
   let q599 := q524 + q598
   have q600 := HeckeWeil.Money.payScale 532480000 2 (q599 + q585 + q596) (q586 + q596) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q597
   have q601 := HeckeWeil.Money.payLeaf 0 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q602 := HeckeWeil.Money.payRight 532480000 q593 q543 q540 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q542 _ q601)
   have q603 := HeckeWeil.Money.payRight _ _ _ q576 _ (HeckeWeil.Money.payRight _ _ _ q592 _ q602)
   have q604 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q600 (HeckeWeil.Money.payRight _ _ _ q586 _ q603)
   have q605 := HeckeWeil.Money.payLeaf 532480000 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q606 := HeckeWeil.Money.payLeft _ _ _ q564 _ (HeckeWeil.Money.payRight _ _ _ q584 _ q605)
   have q607 := HeckeWeil.Money.payLeft _ _ _ q596 _ (HeckeWeil.Money.payRight _ _ _ q599 _ q606)
   have q608 := HeckeWeil.Money.payLe _ _ _ _ _ _ q604 q607 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
   have q609 := HeckeWeil.Money.payRight _ _ _ q571 _ (@HeckeWeil.Money.payRight 20480 _ q535 q575 q534 (@HeckeWeil.Money.payLeaf 0 20480 q534))
   let q610 := q584 + HeckeWeil.Money.scale 1064960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q564
   let q611 := q599 + q610
   have q612 := HeckeWeil.Money.payRight _ _ _ q611 _ (HeckeWeil.Money.payLeft _ _ _ q595 _ q609)
   have q613 := HeckeWeil.Money.payLeft _ _ _ q570 _ (HeckeWeil.Money.payLeaf 0 20480 q529)
   let q614 := HeckeWeil.Money.scale 0 q534
   have q615 := HeckeWeil.Money.payLeft _ _ _ (q575 + q614) _ q613
   have q616 := HeckeWeil.Money.payRight _ _ _ q611 _ (HeckeWeil.Money.payLeft _ _ _ q595 _ q615)
   have q617 := HeckeWeil.Money.payLeft _ _ _ q614 _ (HeckeWeil.Money.payLeaf 0 20480 q531)
   let q618 := HeckeWeil.Money.scale 20480 q529 + q570
   have q619 := HeckeWeil.Money.payRight 20480 (q575 + q614) (q532 + q614) q618 q531 q617
   have q620 := HeckeWeil.Money.payRight _ _ _ q611 _ (HeckeWeil.Money.payLeft _ _ _ q595 _ q619)
   have q621 := HeckeWeil.Money.Translate.rdiv (L u ^ 2000 :) q158
   have q622 := HeckeWeil.Money.NormLemma.tr _ _ _ q621 (@HeckeWeil.Money.NormLemma.tr _ _ q533 (@HeckeWeil.Money.NormLemma.co₂ _ _ q496 q528 q528 q505 (@HeckeWeil.Money.NormLemma.rr q528)) (@HeckeWeil.Money.NormLemma.ticomm q496 q528))
   have q623 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q163 _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 399)
   have q624 := HeckeWeil.Money.NormLemma.tr _ _ _ q623 (HeckeWeil.Money.NormLemma.rpnat q4 399)
   have q625 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q163 (Nat.cast (OfNat.ofNat (nat_lit 400)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 400) q624
   have q626 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ti1 q7) q625
   have q627 := HeckeWeil.Money.NormLemma.tr _ _ _ q626 (HeckeWeil.Money.NormLemma.ticomm q7 q514)
   have q628 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q627)
   have q629 := HeckeWeil.Money.NormLemma.tr _ _ _ q628 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q630 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q629
   have q631 := HeckeWeil.Money.Translate.r_le _ (torRadiusV u 1) _ _ q622 q630
   let q636 := q618 + (q532 + q614)
   have q637 := HeckeWeil.Money.payRight _ _ _ q636 _ (@HeckeWeil.Money.payLeft 20480 _ q592 q594 q6 (@HeckeWeil.Money.payLeft 20480 q537 _ q538 q6 (@HeckeWeil.Money.payLeaf 20480 20480 q6)))
   let q638 := HeckeWeil.Money.scale 16997076413148 1 + HeckeWeil.Money.scale 0 q29
   let q639 := q638 + q598
   let q640 := q639 + q610
   have q641 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16997076413148 1) _ (HeckeWeil.Money.payLeaf 0 20480 q29)
   have q642 := HeckeWeil.Money.payLeft _ _ _ q610 _ (HeckeWeil.Money.payLeft _ _ _ q598 _ q641)
   have q643 := HeckeWeil.Money.payLeft _ _ _ (q636 + q595) _ q642
   have q644 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q640 _ q637) q643
   have q645 := HeckeWeil.Money.payRight _ _ _ q636 _ (@HeckeWeil.Money.payLeft 20480 _ _ q594 q9 (@HeckeWeil.Money.payRight 20480 q538 _ q537 q9 (@HeckeWeil.Money.payLeaf 20480 20480 q9)))
   have q650 := fun (q646 : 0 < q528) => have q649 := (fun (q647 : q158 ≤ 0) => have q648 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q158) q647 :); (HeckeWeil.Money.absurdLe _ _ q648 q646 :) :);
     (HeckeWeil.Money.refuteLe _ _ q649 :)
   have q656 := fun (q651 : 0 < q533) (q652 : 0 ≤ q496) => have q655 := (fun (q653 : q528 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q653 q652) q651 :); (HeckeWeil.Money.refuteLe _ _ q655 :)
   have q661 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1064960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 49152000 479232000 q36)
   have q662 := HeckeWeil.Money.payRight _ _ _ q639 _ (HeckeWeil.Money.payLeft _ _ _ q564 _ q661)
   let q663 := q537 + HeckeWeil.Money.scale 40960 q9
   let q664 := q636 + (q663 + q594)
   let q665 := HeckeWeil.Money.scale 49152000 q36
   let q666 := q665 + HeckeWeil.Money.scale 1064960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q564
   let q667 := q639 + q666
   let q668 := q667 + q664
   have q669 := HeckeWeil.Money.payScale 53248000 9 q668 (q640 + q664) q36 (HeckeWeil.Money.payLeft _ _ _ q664 _ q662)
   have q670 := HeckeWeil.Money.payRight _ _ _ q636 _ (@HeckeWeil.Money.payRight 532480000 q594 _ q663 q539 (@HeckeWeil.Money.payLeft 532480000 q540 _ q593 q539 (@HeckeWeil.Money.payLeaf 532480000 532480000 q539)))
   let q671 := HeckeWeil.Money.scale 1064960000 q539
   let q672 := q636 + (q663 + (q671 + q593))
   have q673 := HeckeWeil.Money.payScale 53248000 10 q668 (q667 + q672) q539 (HeckeWeil.Money.payRight _ _ _ q667 _ q670)
   have q674 := HeckeWeil.Money.payLe _ _ _ _ _ _ q669 q673 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q4 8 9 q237))
   have q677 := HeckeWeil.Money.payLeft 532480000 (q665 + HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) (q665 + HeckeWeil.Money.scale 1064960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) q564
     (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) (HeckeWeil.Money.payRight _ _ _ q665 _ q605)
   let q678 := HeckeWeil.Money.scale 0 q34
   let q679 := HeckeWeil.Money.scale 24522202120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q678
   let q680 := q638 + q679
   have q681 := HeckeWeil.Money.payLeft _ _ _ q672 _ (HeckeWeil.Money.payRight _ _ _ q680 _ q677)
   have q682 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24522202120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 532480000 q34)
   have q683 := HeckeWeil.Money.payLeft _ _ _ q666 _ (HeckeWeil.Money.payRight _ _ _ q638 _ q682)
   have q684 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q681 (HeckeWeil.Money.payLeft _ _ _ q672 _ q683)
   have q685 := HeckeWeil.Money.payRight _ _ _ q680 _ (@HeckeWeil.Money.payLeft 532480000 _ q522 q564 q36 (@HeckeWeil.Money.payLeft 532480000 q665 _ _ q36 (@HeckeWeil.Money.payLeaf 49152000 532480000 q36)))
   have q691 := fun (q686 : 0 < q496) (q687 : 0 ≤ q4) => have q690 := (fun (q688 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1999 q687 q688) q686 :); (HeckeWeil.Money.refuteLe _ _ q690 :)
   have q697 := fun (q692 : 0 < q533) (q693 : 0 ≤ q528) => have q696 := (fun (q694 : q496 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q693 q694) q692 :); (HeckeWeil.Money.refuteLe _ _ q696 :)
   have q698 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q158)
   have q699 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q158) q698
   have q703 := HeckeWeil.Money.payRight _ _ _ q522 _ (@HeckeWeil.Money.payRight 20480 _ _ q548 q517 (@HeckeWeil.Money.payLeft 20480 q518 q556 q563 q517 (@HeckeWeil.Money.payLeaf 20480 20480 q517)))
   have q704 := HeckeWeil.Money.payLeft _ _ _ q672 _ (HeckeWeil.Money.payRight _ _ _ q680 _ q703)
   let q705 := q518 + q563
   have q706 := HeckeWeil.Money.payLeft _ _ _ q705 _ (HeckeWeil.Money.payLeaf 0 20480 q515)
   have q707 := HeckeWeil.Money.payRight _ _ _ q680 _ (HeckeWeil.Money.payRight _ _ _ q522 _ q706)
   have q708 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q672 _ q707) (@HeckeWeil.Money.payLeft 20480 _ _ q672 q29 (@HeckeWeil.Money.payLeft 20480 q680 _ _ q29
     (@HeckeWeil.Money.payLeft 20480 q638 q524 q679 q29 q641)))
   let q712 := HeckeWeil.Money.scale 20480 q515
   let q713 := q522 + (q712 + q705)
   have q714 := HeckeWeil.Money.payLeft _ _ _ q713 _ (@HeckeWeil.Money.payLeft 16997076413148 _ q524 q679 _ (@HeckeWeil.Money.payLeft 16997076413148 _ _ q523 _ (@HeckeWeil.Money.payLeaf 0 16997076413148 _)))
   let q715 := HeckeWeil.Money.scale 0 1 + q523
   let q716 := q715 + q679 + q713 + q672
   have q717 := HeckeWeil.Money.payScale 2452326708 6931 q716 (q524 + q679 + q713 + q672) 1 (HeckeWeil.Money.payLeft _ _ _ q672 _ q714)
   have q718 := HeckeWeil.Money.payLeft _ _ _ q713 _ (@HeckeWeil.Money.payRight 24523267080000 q679 _ q715 _ (@HeckeWeil.Money.payLeft 24523267080000 _ _ q678 _ (@HeckeWeil.Money.payLeaf 24522202120000 24523267080000 _)))
   let q719 := q715 + (HeckeWeil.Money.scale 49045469200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q678) + q713 + q672
   have q720 := HeckeWeil.Money.payScale 2452326708 10000 q716 q719 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q672 _ q718)
   have q721 := HeckeWeil.Money.payLt _ _ _ _ _ _ q717 q720 HeckeWeil.Money.LogConst.lower
   have q722 := HeckeWeil.Money.payLeaf 24525739810000 24519729390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q723 := HeckeWeil.Money.payRight _ _ _ q715 _ (HeckeWeil.Money.payLeft _ _ _ q678 _ q722)
   have q724 := HeckeWeil.Money.payLeft _ _ _ q672 _ (HeckeWeil.Money.payLeft _ _ _ q713 _ q723)
   let q725 := HeckeWeil.Money.scale 24525739810000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q678
   let q726 := q715 + q725 + q713 + q672
   have q727 := HeckeWeil.Money.payScale 2451972939 10000 q726 q719 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q724
   have q728 := HeckeWeil.Money.payLeft _ _ _ q523 _ (HeckeWeil.Money.payLeaf 0 16997076413148 1)
   have q729 := HeckeWeil.Money.payLeft _ _ _ q713 _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q728)
   let q730 := q524 + q725 + q713 + q672
   have q731 := HeckeWeil.Money.payScale 2451972939 6932 q726 q730 1 (HeckeWeil.Money.payLeft _ _ _ q672 _ q729)
   have q732 := HeckeWeil.Money.payLt _ _ _ _ _ _ q727 q731 HeckeWeil.Money.LogConst.upper
   have q734 := HeckeWeil.Money.payLeft _ _ _ q713 _ (@HeckeWeil.Money.payRight 2472730000 _ q725 q524 _ (@HeckeWeil.Money.payLeft 2472730000 _ _ q678 _ (@HeckeWeil.Money.payLeaf 24523267080000 2472730000 _)))
   let q735 := q524 + (HeckeWeil.Money.scale 24523267080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q678)
   let q736 := q735 + q713
   let q737 := q736 + q672
   have q738 := HeckeWeil.Money.payScale 130000 19021 q737 q730 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q672 _ q734)
   have q739 := HeckeWeil.Money.payRight _ _ _ q736 _ (@HeckeWeil.Money.payRight 532480000 _ _ q636 _ (@HeckeWeil.Money.payRight 532480000 _ _ q663 _ (@HeckeWeil.Money.payRight 532480000 q593 q543 q671 _
     (HeckeWeil.Money.payRight _ _ _ q542 _ q601))))
   have q740 := HeckeWeil.Money.payScale 130000 4096 q737 (q736 + (q636 + (q663 + (q671 + q543)))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q739
   have q741 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q742 := HeckeWeil.Money.payRight _ _ _ q636 _ (@HeckeWeil.Money.payRight 532480000 q544 _ q663 q539 (@HeckeWeil.Money.payLeft 532480000 q540 q671 q543 q539 (@HeckeWeil.Money.payLeaf 532480000 532480000 q539)))
   have q743 := HeckeWeil.Money.payRight _ _ _ q663 _ (@HeckeWeil.Money.payRight 532480000 q543 _ q540 q541 (@HeckeWeil.Money.payLeft 532480000 q542 _ _ q541 (@HeckeWeil.Money.payLeaf 532480000 532480000 q541)))
   have q744 := HeckeWeil.Money.payRight _ _ _ q736 _ (HeckeWeil.Money.payRight _ _ _ q636 _ q743)
   have q748 := HeckeWeil.Money.payRight _ _ _ q735 _ (@HeckeWeil.Money.payRight 20480 _ _ q522 q519 (@HeckeWeil.Money.payRight 20480 q520 q705 q712 q519 (@HeckeWeil.Money.payRight 20480 _ q563 q518 q519
     (HeckeWeil.Money.payLeaf 20480 20480 q519))))
   let q749 := q663 + (q540 + (HeckeWeil.Money.scale 1064960000 q541 + HeckeWeil.Money.scale 532480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
   have q750 := HeckeWeil.Money.payLeft _ _ _ (q636 + q749) _ q748
   have q751 := HeckeWeil.Money.payLeft _ _ _ q749 _ (@HeckeWeil.Money.payRight 20480 _ q536 q618 q534 (@HeckeWeil.Money.payRight 20480 q614 q535 q532 q534 (@HeckeWeil.Money.payLeaf 0 20480 q534)))
   let q752 := q522 + (q712 + q520)
   have q753 := HeckeWeil.Money.payRight _ _ _ (q735 + q752) _ q751
   have q755 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24523267080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 532480000 q34)
   have q756 := HeckeWeil.Money.payLeft _ _ _ q752 _ (HeckeWeil.Money.payRight _ _ _ q524 _ q755)
   let q757 := q618 + q536
   have q758 := HeckeWeil.Money.payLeft _ _ _ (q757 + (q663 + q544)) _ q756
   have q760 := HeckeWeil.Money.payRight _ _ _ q757 _ (@HeckeWeil.Money.payLeft 20480 _ q663 q544 q9 (@HeckeWeil.Money.payRight 20480 q538 _ q537 q9 (@HeckeWeil.Money.payLeaf 20480 20480 q9)))
   let q761 := q526 + q752
   have q762 := HeckeWeil.Money.payRight _ _ _ q761 _ (@HeckeWeil.Money.payLeft 20480 q757 _ q545 q530 (@HeckeWeil.Money.payLeft 20480 q618 _ q536 q530 (@HeckeWeil.Money.payRight 20480 q570 _ _ q530 (HeckeWeil.Money.payLeaf 0 20480 q530))))
   have q768 := fun (q513 : (¬L u ^ 2000 / q158 ≤ torRadiusV u 1 :)) => have q632 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q631 q513) :); have q633 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.DB.Same.nn q516 _ (@HeckeWeil.Money.DB.invSame q516) (@HeckeWeil.Money.DB.mulNN q514 q7 (@HeckeWeil.Money.DB.evenNN q4 200) q206)) q632 :); have q634 := (HeckeWeil.Money.weakenEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q633) :); have q635 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q612 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q616 q620) q634 :); have q657 := (HeckeWeil.Money.protectCut _ q656 q633
     (HeckeWeil.Money.DB.evenNN q4 1000) :); have q658 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ q650 q657) q169 :); have q659 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q181 q658) :);
     have q660 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q644 (HeckeWeil.Money.payRight _ _ _ q640 _ q645) (HeckeWeil.Money.flipEq _ _ q659) :); have q675 := (HeckeWeil.Money.stepLL _ _ _ q635 (HeckeWeil.Money.stepLL _ _ _ q660 q674) :);
     have q676 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q589 q608) q675 :); have q700 := (HeckeWeil.Money.protectCut _ q691 (HeckeWeil.Money.protectCut _ q697 q633 q699) q237 :);
     have q701 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q700) :); have q702 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q684 (HeckeWeil.Money.payLeft _ _ _ q672 _ q685) q701 :); have q709 := (HeckeWeil.Money.DB.mulPP _ _
     (HeckeWeil.Money.DB.evenPos _ 400 q700) q143 :); have q710 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q709) :); have q711 := (HeckeWeil.Money.stepLL _ _ _ q702
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q704 q708 q710) :); have q733 := (HeckeWeil.Money.stepLT _ _ _ q711 (HeckeWeil.Money.stepTT _ _ _ q721 q732) :); have q745 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9) q700 :);
     have q746 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q736 _ q742) q744 (HeckeWeil.Money.DB.logPosLe _ _ q745 q302) :); have q747 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q738 q740 q741) q746 :); have q754 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q750 q753 (@HeckeWeil.Money.DB.logPosLt _ q533 (@HeckeWeil.Money.DB.Same.pos q516 _
     (@HeckeWeil.Money.DB.invSame q516) q709) q632) :); have q759 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 532480000 _ _ _ q541 (@HeckeWeil.Money.payRight 532480000 _ q749 _ q541 q743)) q758
     (@HeckeWeil.Money.Bridge.cmpLe _ q29 q541 (@HeckeWeil.Money.Bridge.right q29) _ q3 q34 (HeckeWeil.Money.Bridge.right q3) (@HeckeWeil.Money.stepTL _ q259 q29 q745 q302) (HeckeWeil.Money.DB.logPosLe _ _ q143 q145)) :);
     have q763 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q181 q658) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q158 q8 q158 q166 (HeckeWeil.Money.NormLemma.rr q158)) (@And.left _ _
     (@seedGrid_boundsV u))) :); have q764 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q761 _ q760) q762 q763 :); have q765 := (HeckeWeil.Money.stepTL _ _ _ q754 (HeckeWeil.Money.stepLL _ _ _ q759 q764) :);
     have q766 := (HeckeWeil.Money.stepTT _ _ _ q733 (HeckeWeil.Money.stepLT _ _ _ q747 q765) :); have q767 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q581 q676) q766 :); (HeckeWeil.Money.crash _ q767 :)
   let q770 := seedScaleV u s * L u ^ 3500
   have q775 := fun (q771 : q4 < 0) => have q774 := (fun (q772 : 0 ≤ q3) => have q773 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q3) q772 :); (HeckeWeil.Money.absurdLe _ _ q773 q771 :) :);
     (HeckeWeil.Money.refuteLe _ _ q774 :)
   let q777 := q4 ^ 1003
   have q781 := fun (q776 : q777 < 0) => have q780 := (fun (q778 : 0 ≤ q4) => have q779 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q4 501) q778 :); (HeckeWeil.Money.absurdLe _ _ q779 q776 :) :);
     (HeckeWeil.Money.refuteLe _ _ q780 :)
   let q783 := q777⁻¹
   have q787 := fun (q782 : q783 < 0) => have q786 := (fun (q784 : 0 ≤ q777) => have q785 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q777) q784 :); (HeckeWeil.Money.absurdLe _ _ q785 q782 :) :);
     (HeckeWeil.Money.refuteLe _ _ q786 :)
   let q789 := q783 * s
   have q794 := fun (q788 : q789 < 0) (q790 : 0 ≤ s) => have q793 := (fun (q791 : 0 ≤ q783) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q791 q790) q788 :); (HeckeWeil.Money.refuteLe _ _ q793 :)
   let q811 := q4 ^ 3500
   let q812 := q811 * q789
   let q813 := HeckeWeil.Money.NormLemma.qp 9 0 * q497
   let q818 := Real.log q783
   let q819 := Real.log q777
   let q822 := Real.log q811
   let q826 := HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 20480000 q822
   have q827 := HeckeWeil.Money.payLeft _ _ _ q826 _ (HeckeWeil.Money.payLeaf 0 71680000000 q36)
   let q828 := HeckeWeil.Money.scale 20480000 q819
   let q829 := HeckeWeil.Money.scale 20480000 (Real.log q789)
   let q830 := HeckeWeil.Money.scale 20480000 q818 + q829
   let q831 := q828 + q830
   let q832 := HeckeWeil.Money.scale 10178560000 q34
   let q833 := HeckeWeil.Money.scale 20357120000 (Real.log 1) + q832
   let q834 := HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327187694040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q833
   let q835 := HeckeWeil.Money.scale 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q834
   have q836 := HeckeWeil.Money.payRight _ _ _ q835 _ (HeckeWeil.Money.payLeft _ _ _ q831 _ q827)
   let q837 := HeckeWeil.Money.scale 20480000 (Real.log s)
   let q838 := Real.log q812
   let q839 := HeckeWeil.Money.scale 20480000 q838
   let q840 := HeckeWeil.Money.scale 20480000 q531
   let q841 := q839 + q840
   let q842 := q837 + q841
   let q843 := Real.log q497
   let q844 := HeckeWeil.Money.scale 20480000 q843
   let q845 := Real.log q813
   let q846 := HeckeWeil.Money.scale 20480000 q845
   let q847 := q844 + (q846 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)))
   let q848 := q842 + q847
   let q849 := HeckeWeil.Money.scale 10178560000 q20
   let q850 := HeckeWeil.Money.scale 10178560000 q22
   let q851 := q849 + q850
   let q852 := HeckeWeil.Money.scale 10178560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q851
   let q853 := q852 + (HeckeWeil.Money.scale 10178560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20357120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q854 := q848 + q853
   let q855 := HeckeWeil.Money.scale 0 q36
   let q856 := HeckeWeil.Money.scale 71680000000 q36
   let q857 := q856 + q826 + q831
   let q858 := q835 + q857
   have q859 := HeckeWeil.Money.payScale 20480000 3500 (q835 + (q855 + q826 + q831) + q854) (q858 + q854) q36 (HeckeWeil.Money.payLeft _ _ _ q854 _ q836)
   have q860 := HeckeWeil.Money.payLeft _ _ _ q831 _ (@HeckeWeil.Money.payRight 20480000 q826 _ q855 q822 (@HeckeWeil.Money.payRight 20480000 _ _ _ q822 (@HeckeWeil.Money.payLeaf 20480000 20480000 q822)))
   have q861 := HeckeWeil.Money.payLeft _ _ _ q854 _ (HeckeWeil.Money.payRight _ _ _ q835 _ q860)
   let q863 := HeckeWeil.Money.scale 40960000 q822
   let q864 := HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q863
   let q865 := q855 + q864
   have q866 := HeckeWeil.Money.payRight _ _ _ q865 _ (@HeckeWeil.Money.payLeft 20480000 _ q828 q830 q819 (@HeckeWeil.Money.payLeaf 0 20480000 q819))
   have q867 := HeckeWeil.Money.payLeft _ _ _ q854 _ (HeckeWeil.Money.payRight _ _ _ q835 _ q866)
   let q868 := HeckeWeil.Money.scale 0 q819 + q830
   have q869 := HeckeWeil.Money.payLeft _ _ _ q868 _ (@HeckeWeil.Money.payLeft 20541440000 q855 _ q864 q36 (@HeckeWeil.Money.payLeaf 0 20541440000 q36))
   have q870 := HeckeWeil.Money.payLeft _ _ _ q854 _ (HeckeWeil.Money.payRight _ _ _ q835 _ q869)
   let q871 := HeckeWeil.Money.scale 20541440000 q36 + q864
   have q872 := HeckeWeil.Money.payScale 20480000 1003 (q835 + (q865 + q868) + q854) (q835 + (q871 + q868) + q854) q36 q870
   have q874 := HeckeWeil.Money.payRight _ _ _ q871 _ (@HeckeWeil.Money.payLeft 20480000 _ q828 q830 q819 (@HeckeWeil.Money.payLeaf 0 20480000 q819))
   have q875 := HeckeWeil.Money.payLeft _ _ _ q854 _ (HeckeWeil.Money.payRight _ _ _ q835 _ q874)
   have q876 := HeckeWeil.Money.payRight _ _ _ q871 _ (@HeckeWeil.Money.payRight 20480000 q830 _ q828 q818 (@HeckeWeil.Money.payLeft 20480000 _ _ q829 q818 (@HeckeWeil.Money.payLeaf 20480000 20480000 q818)))
   have q877 := HeckeWeil.Money.payLeft _ _ _ q854 _ (HeckeWeil.Money.payRight _ _ _ q835 _ q876)
   have q879 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payLeaf 0 20480000 q531)
   have q880 := HeckeWeil.Money.payLeft _ _ _ q847 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q879)
   let q881 := q828 + (HeckeWeil.Money.scale 40960000 q818 + q829)
   let q882 := q835 + (q871 + q881)
   have q883 := HeckeWeil.Money.payRight _ _ _ q882 _ (HeckeWeil.Money.payLeft _ _ _ q853 _ q880)
   have q884 := HeckeWeil.Money.payRight _ _ _ q835 _ (@HeckeWeil.Money.payLeft 40960000000 q871 _ q881 q36 (@HeckeWeil.Money.payLeft 40960000000 _ _ q864 q36 (@HeckeWeil.Money.payLeaf 20541440000 40960000000 q36)))
   let q885 := q837 + (q839 + q575)
   let q886 := q885 + q847
   let q887 := q886 + q853
   let q888 := HeckeWeil.Money.scale 61501440000 q36
   let q889 := q888 + q864 + q881
   let q890 := q835 + q889 + q887
   have q891 := HeckeWeil.Money.payScale 20480000 2000 (q882 + q887) q890 q36 (HeckeWeil.Money.payLeft _ _ _ q887 _ q884)
   have q893 := HeckeWeil.Money.payLeaf 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 101785600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q894 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10178560000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q893
   have q895 := HeckeWeil.Money.payLeft _ _ _ q889 _ (HeckeWeil.Money.payLeft _ _ _ q834 _ q894)
   let q896 := HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q834 + q889
   let q897 := q896 + q887
   have q898 := HeckeWeil.Money.payScale 10178560000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q897 q890 1 (HeckeWeil.Money.payLeft _ _ _ q887 _ q895)
   have q899 := HeckeWeil.Money.payLeaf 10178560000 10178560000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q900 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1) _ q899
   have q901 := HeckeWeil.Money.payLeft _ _ _ q889 _ (HeckeWeil.Money.payLeft _ _ _ q834 _ q900)
   have q902 := HeckeWeil.Money.payScale 10178560000 1 q897 (HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 20357120000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q834 + q889 + q887)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q887 _ q901)
   have q906 := HeckeWeil.Money.payLeaf 10178560000 10178560000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q907 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q906
   have q908 := HeckeWeil.Money.payRight _ _ _ q886 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q907)
   have q910 := HeckeWeil.Money.payLeaf 20357120000 20357120000 (Real.log 1)
   have q911 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327187694040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q832 _ q910)
   have q912 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q911
   let q913 := q852 + (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20357120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q914 := HeckeWeil.Money.payLeft _ _ _ (q886 + q913) _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q912)
   have q916 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
   have q917 := HeckeWeil.Money.payRight _ _ _ q844 _ (HeckeWeil.Money.payRight _ _ _ q846 _ q916)
   have q918 := HeckeWeil.Money.payLeft _ _ _ q913 _ (HeckeWeil.Money.payRight _ _ _ q885 _ q917)
   let q919 := HeckeWeil.Money.scale 40714240000 (Real.log 1) + q832
   let q920 := HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327187694040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q919) + q889
   have q921 := HeckeWeil.Money.payLeaf 20357120000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q922 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q921
   have q923 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q922
   let q924 := q885 + (q844 + (q846 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))))
   have q925 := HeckeWeil.Money.payRight _ _ _ q924 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q923)
   let q926 := q924 + (q852 + (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20377600000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q927 := HeckeWeil.Money.payScale 20480000 1 (q920 + (q924 + q913)) (q920 + q926) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q920 _ q925)
   have q928 := HeckeWeil.Money.payLeaf 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327187694040000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q929 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q919 _ q928)
   have q930 := HeckeWeil.Money.payLeft _ _ _ q926 _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q929)
   have q933 := HeckeWeil.Money.payLeaf 20480000 20357120000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q934 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q933
   have q935 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q934
   have q936 := HeckeWeil.Money.payRight _ _ _ q924 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q935)
   let q937 := HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327187714520000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q919)
   let q938 := q937 + q889
   let q939 := q924 + (q852 + (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q940 := HeckeWeil.Money.payScale 10178560000 2 (q938 + q939) (q938 + (q924 + (q852 + (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20377600000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q938 _ q936)
   have q941 := HeckeWeil.Money.payLeaf 0 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q942 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20377600000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q941
   have q943 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q942
   have q944 := HeckeWeil.Money.payRight _ _ _ q924 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q943)
   have q945 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q940 (HeckeWeil.Money.payRight _ _ _ q938 _ q944)
   have q946 := HeckeWeil.Money.payLeft _ _ _ q881 _ (@HeckeWeil.Money.payRight 10178560000 q864 _ q888 _ (@HeckeWeil.Money.payLeft 10178560000 _ _ q863 _ (@HeckeWeil.Money.payLeaf 10178560000 10178560000 _)))
   have q947 := HeckeWeil.Money.payLeft _ _ _ q939 _ (HeckeWeil.Money.payRight _ _ _ q937 _ q946)
   have q949 := HeckeWeil.Money.payLeaf 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167357400000 20357120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q950 := HeckeWeil.Money.scale 30535680000 (Real.log 1) + q832
   have q951 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q950 _ q949)
   let q952 := q888 + (HeckeWeil.Money.scale 20357120000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q863) + q881
   have q953 := HeckeWeil.Money.payLeft _ _ _ q939 _ (HeckeWeil.Money.payLeft _ _ _ q952 _ q951)
   let q954 := HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167357400000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q950) + q952
   have q955 := HeckeWeil.Money.payScale 10178560000 2 (q954 + q939)
     (HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327187714520000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q950) + q952 + q939) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q953
   have q956 := HeckeWeil.Money.payLeaf 30535680000 10178560000 (Real.log 1)
   have q957 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327187714520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q832 _ q956)
   have q958 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q957
   have q959 := HeckeWeil.Money.payLeft _ _ _ q939 _ (HeckeWeil.Money.payLeft _ _ _ q952 _ q958)
   have q960 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q941
   have q961 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q960
   have q962 := HeckeWeil.Money.payRight _ _ _ q924 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q961)
   have q964 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q845)
   have q965 := HeckeWeil.Money.payRight _ _ _ q885 _ (HeckeWeil.Money.payRight _ _ _ q844 _ q964)
   let q966 := q852 + (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q967 := HeckeWeil.Money.payRight _ _ _ q954 _ (HeckeWeil.Money.payLeft _ _ _ q966 _ q965)
   let q968 := HeckeWeil.Money.scale 0 q845
   have q969 := HeckeWeil.Money.payRight _ _ _ q844 _ (HeckeWeil.Money.payRight _ _ _ q968 _ q916)
   have q970 := HeckeWeil.Money.payLeft _ _ _ q966 _ (HeckeWeil.Money.payRight _ _ _ q885 _ q969)
   let q971 := q968 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
   have q972 := HeckeWeil.Money.payLeft 20480000 q844 (HeckeWeil.Money.scale 40960000 q843) q971 q843 (HeckeWeil.Money.payLeaf 20480000 20480000 q843)
   have q973 := HeckeWeil.Money.payLeft _ _ _ q966 _ (HeckeWeil.Money.payRight _ _ _ q885 _ q972)
   have q974 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q954 _ q970) (HeckeWeil.Money.payRight _ _ _ q954 _ q973)
   have q979 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log s)
   let q980 := q844 + q971
   have q981 := HeckeWeil.Money.payLeft _ _ _ q980 _ (HeckeWeil.Money.payLeft _ _ _ q841 _ q979)
   have q982 := HeckeWeil.Money.payRight _ _ _ q954 _ (HeckeWeil.Money.payLeft _ _ _ q966 _ q981)
   have q983 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ q954 q531 (@HeckeWeil.Money.payLeft 20480000 _ _ q966 q531 (@HeckeWeil.Money.payLeft 20480000 q885 q842 _ q531
     (HeckeWeil.Money.payRight _ _ _ q837 _ q879)))) q982
   have q988 := fun (q984 : 0 < q813) => have q987 := (fun (q985 : q497 ≤ 0) => have q986 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 9 0 q497) q985 :); (HeckeWeil.Money.absurdLe _ _ q986 q984 :) :);
     (HeckeWeil.Money.refuteLe _ _ q987 :)
   have q991 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30535680000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 10178560000 q34)
   have q992 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167357400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q991
   have q993 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q992
   let q994 := HeckeWeil.Money.scale 40960000 (Real.log s) + q841 + q980 + q966
   have q995 := HeckeWeil.Money.payLeft _ _ _ q994 _ (HeckeWeil.Money.payLeft _ _ _ q952 _ q993)
   have q996 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10178560000 _ _ _ _ (@HeckeWeil.Money.payRight 10178560000 q889 q952 _ _ q946)) q995
   let q997 := HeckeWeil.Money.scale 30535680000 (Real.log 1) + q678
   let q998 := HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167357400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q997
   let q999 := HeckeWeil.Money.scale 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q998
   have q1000 := HeckeWeil.Money.payRight _ _ _ q999 _ (@HeckeWeil.Money.payLeft 10178560000 _ _ q881 q36 (@HeckeWeil.Money.payLeft 10178560000 q888 q856 q864 q36 (@HeckeWeil.Money.payLeaf 61501440000 10178560000 q36)))
   have q1006 := fun (q1001 : 0 < q497) (q1002 : 0 ≤ s) => have q1005 := (fun (q1003 : q496 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1003 q1002) q1001 :); (HeckeWeil.Money.refuteLe _ _ q1005 :)
   have q1012 := fun (q1008 : 0 ≤ q777) => have q1011 := (fun (q1009 : q4 < 0) => have q1010 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.oddSame q4 501) q1009 :); (HeckeWeil.Money.absurdLt _ _ q1010 q1008 :) :);
     (HeckeWeil.Money.refuteLt _ _ q1011 :)
   have q1017 := fun (q1013 : 0 ≤ q783) => have q1016 := (fun (q1014 : q777 < 0) => have q1015 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame q777) q1014 :); (HeckeWeil.Money.absurdLt _ _ q1015 q1013 :) :);
     (HeckeWeil.Money.refuteLt _ _ q1016 :)
   have q1023 := fun (q1018 : 0 ≤ q789) (q1019 : 0 < s) => have q1022 := (fun (q1020 : q783 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q1020 q1019) q1018 :); (HeckeWeil.Money.refuteLt _ _ q1022 :)
   let q1028 := q856 + q864
   have q1029 := HeckeWeil.Money.payRight _ _ _ q1028 _ (@HeckeWeil.Money.payRight 20480000 q830 _ q828 q818 (@HeckeWeil.Money.payLeft 20480000 _ _ q829 q818 (@HeckeWeil.Money.payLeaf 20480000 20480000 q818)))
   let q1030 := q842 + q980 + q966
   have q1031 := HeckeWeil.Money.payLeft _ _ _ q1030 _ (HeckeWeil.Money.payRight _ _ _ q999 _ q1029)
   have q1032 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1031 (@HeckeWeil.Money.payRight 20480000 q1030 q994 _ _ (HeckeWeil.Money.payLeft _ _ _ q966 _ q981))
   have q1033 := HeckeWeil.Money.payRight _ _ _ q1028 _ (@HeckeWeil.Money.payRight 20480000 q830 _ q828 _ (@HeckeWeil.Money.payRight 20480000 q829 _ _ _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
   have q1034 := HeckeWeil.Money.payLeft _ _ _ q1030 _ (HeckeWeil.Money.payRight _ _ _ q999 _ q1033)
   have q1040 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q822)
   have q1041 := HeckeWeil.Money.payLeft _ _ _ q831 _ (HeckeWeil.Money.payRight _ _ _ q856 _ q1040)
   have q1042 := HeckeWeil.Money.payLeft _ _ _ q1030 _ (HeckeWeil.Money.payRight _ _ _ q999 _ q1041)
   have q1043 := HeckeWeil.Money.payRight _ _ _ q837 _ (@HeckeWeil.Money.payLeft 20480000 q839 _ q840 q838 (@HeckeWeil.Money.payLeaf 20480000 20480000 q838))
   have q1044 := HeckeWeil.Money.payLeft _ _ _ q966 _ (HeckeWeil.Money.payLeft _ _ _ q980 _ q1043)
   let q1045 := q999 + q857
   have q1049 := HeckeWeil.Money.payLeaf 0 10178560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1050 := HeckeWeil.Money.payLeft _ _ _ (q849 + q243) _ q1049
   have q1051 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1050
   let q1052 := q837 + (HeckeWeil.Money.scale 40960000 q838 + q840) + q980
   have q1053 := HeckeWeil.Money.payRight _ _ _ q1045 _ (HeckeWeil.Money.payRight _ _ _ q1052 _ q1051)
   have q1054 := HeckeWeil.Money.payRight _ _ _ q849 _ (HeckeWeil.Money.payLeaf 0 10178560000 q22)
   have q1055 := HeckeWeil.Money.payRight 10178560000 (q849 + q243) q851 (HeckeWeil.Money.scale 10178560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q22 q1054
   have q1056 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1055
   have q1057 := HeckeWeil.Money.payRight _ _ _ q1045 _ (HeckeWeil.Money.payRight _ _ _ q1052 _ q1056)
   have q1058 := HeckeWeil.Money.payLeaf 10178560000 10178560000 q20
   have q1059 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q1058)
   have q1060 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1059
   have q1061 := HeckeWeil.Money.payRight _ _ _ q1045 _ (HeckeWeil.Money.payRight _ _ _ q1052 _ q1060)
   have q1064 := HeckeWeil.Money.payLeaf 0 705475993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1
   have q1065 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10178560000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1064
   have q1066 := HeckeWeil.Money.payLeft _ _ _ q857 _ (HeckeWeil.Money.payLeft _ _ _ q998 _ q1065)
   let q1067 := HeckeWeil.Money.scale 20357120000 q20
   let q1068 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q1067 + q243)
   let q1069 := q1052 + (q1068 + (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q1070 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10178560000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q998 + q857 + q1069
   have q1071 := HeckeWeil.Money.payScale 101785600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032716731644 6931 q1070 (q1045 + q1069) 1 (HeckeWeil.Money.payLeft _ _ _ q1069 _ q1066)
   have q1072 := HeckeWeil.Money.payLeaf 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167357400000 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167316440000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1073 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q997 _ q1072)
   have q1074 := HeckeWeil.Money.payLeft _ _ _ q1069 _ (HeckeWeil.Money.payLeft _ _ _ q857 _ q1073)
   let q1075 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2035712000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000654334673840000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q997) + q857 + q1069
   have q1076 := HeckeWeil.Money.payScale 101785600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032716731644 10000 q1070 q1075 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1074
   have q1079 := HeckeWeil.Money.payLeaf 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327214554070000 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327120119770000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1080 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q997 _ q1079)
   have q1081 := HeckeWeil.Money.payLeft _ _ _ q1069 _ (HeckeWeil.Money.payLeft _ _ _ q857 _ q1080)
   let q1082 := HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327214554070000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q997
   let q1083 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10178560000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1082 + q857 + q1069
   have q1084 := HeckeWeil.Money.payScale 101785600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032712011977 10000 q1083 q1075 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1081
   have q1085 := HeckeWeil.Money.payLeaf 0 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1
   have q1086 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10178560000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1085
   have q1087 := HeckeWeil.Money.payLeft _ _ _ q857 _ (HeckeWeil.Money.payLeft _ _ _ q1082 _ q1086)
   let q1088 := HeckeWeil.Money.scale 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1082 + q857 + q1069
   have q1089 := HeckeWeil.Money.payScale 101785600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032712011977 6932 q1083 q1088 1 (HeckeWeil.Money.payLeft _ _ _ q1069 _ q1087)
   have q1091 := HeckeWeil.Money.payLeaf 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167336920000 47217150000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1092 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q997 _ q1091)
   have q1093 := HeckeWeil.Money.payLeft _ _ _ q1069 _ (HeckeWeil.Money.payLeft _ _ _ q857 _ q1092)
   let q1094 := HeckeWeil.Money.scale 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167336920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q997) + q857
   let q1095 := q1094 + q1069
   have q1096 := HeckeWeil.Money.payScale 4965000 9510 q1095 q1088 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1093
   have q1097 := HeckeWeil.Money.payLeaf 20480000 20336640000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q1098 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1097
   have q1099 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1098
   have q1100 := HeckeWeil.Money.payRight _ _ _ q1052 _ (HeckeWeil.Money.payRight _ _ _ q1068 _ q1099)
   have q1101 := HeckeWeil.Money.payScale 4965000 4096 q1095 (q1094 + (q1052 + (q1068 + (HeckeWeil.Money.scale 20357120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20357120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q1094 _ q1100)
   have q1103 := HeckeWeil.Money.payRight _ _ _ q1067 _ (HeckeWeil.Money.payLeaf 0 10178560000 q22)
   have q1104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1103
   have q1105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10178560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20357120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1104
   have q1106 := HeckeWeil.Money.payRight _ _ _ q1094 _ (HeckeWeil.Money.payRight _ _ _ q1052 _ q1105)
   have q1109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q845)
   have q1110 := HeckeWeil.Money.payRight 20480000 q971 (q846 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) q844 q845 q1109
   have q1111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q1067 + q850) + (HeckeWeil.Money.scale 10178560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20357120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q842 _ q1110)
   have q1113 := HeckeWeil.Money.payRight 10178560000 q851 (q1067 + q850) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q20 (HeckeWeil.Money.payLeft _ _ _ q850 _ q1058)
   have q1114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10178560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20357120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1113
   have q1115 := HeckeWeil.Money.payRight _ _ _ q1094 _ (HeckeWeil.Money.payRight _ _ _ q848 _ q1114)
   have q1116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167336920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q991
   have q1117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1116
   let q1118 := q848 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q851 + (HeckeWeil.Money.scale 10178560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20357120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 10178560000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q1119 := HeckeWeil.Money.payLeft _ _ _ q1118 _ (HeckeWeil.Money.payLeft _ _ _ q857 _ q1117)
   have q1121 := HeckeWeil.Money.payLeaf 20357120000 10178560000 (Real.log 1)
   have q1122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167336920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q832 _ q1121)
   have q1123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1122
   have q1124 := HeckeWeil.Money.payLeft _ _ _ q1118 _ (HeckeWeil.Money.payLeft _ _ _ q857 _ q1123)
   have q1125 := HeckeWeil.Money.payLeaf 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167336920000 20357120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q833 _ q1125)
   have q1127 := HeckeWeil.Money.payLeft _ _ _ q1118 _ (HeckeWeil.Money.payLeft _ _ _ q857 _ q1126)
   have q1128 := HeckeWeil.Money.payScale 10178560000 2 (HeckeWeil.Money.scale 705577779200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226759667024564 1 + HeckeWeil.Money.scale 10178560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1017856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000327167336920000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q833) + q857 + q1118) (q858 + q1118) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1127
   have q1129 := HeckeWeil.Money.payRight _ _ _ q858 _ (@HeckeWeil.Money.payRight 10178560000 _ q853 q848 _ (@HeckeWeil.Money.payLeft 10178560000 _ q852 _ _ (@HeckeWeil.Money.payLeft 10178560000 _ _ q851 _ q1049)))
   have q1135 := fun (q795 : q209 = q210 → q257 = q19 → 0 < q4 → q3 ≤ q257 → 0 < q19) (q796 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q797 : q19 ≤ q3) (q798 : q3 ≤ q257) (q799 : q257 = q19) (q800 : 0 ≤ s) (q801 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q22) (q802 : HeckeWeil.Money.scale 9510 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q803 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q804 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q805 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q806 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q807 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q808 : Real.log 1 = 0) (q809 : 0 < s)
     (q810 : q812 < q813) (q814 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q815 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q816 : q531 = HeckeWeil.Money.scale 2000 q36) (q817 : q818 = -q819) (q820 : q819 = HeckeWeil.Money.scale 1003 q36) (q821 : q822 = HeckeWeil.Money.scale 3500 q36) (q823 : 0 ≤ q811) (q824 : q209 = q210) =>
     have q862 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q859 q861 (@HeckeWeil.Money.flipEq q822 _ q821) :); have q873 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q867 q872 (@HeckeWeil.Money.weakenEq q819 _ q820) :);
     have q878 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q875) q877 (@HeckeWeil.Money.flipEq q818 _ q817) :); have q892 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q883 q891 (@HeckeWeil.Money.weakenEq q531 _ q816) :);
     have q903 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q898 q902 (@HeckeWeil.Money.flipEq _ _ q815) :); have q904 := (HeckeWeil.Money.stepLL _ _ _ q878 (HeckeWeil.Money.stepLL _ _ _ q892 q903) :); have q905 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q862 q873) q904 :); have q909 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q887 _ q901) (HeckeWeil.Money.payRight _ _ _ q896 _ q908) (@HeckeWeil.Money.flipEq _ _ q814) :);
     have q915 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 20357120000 _) q914 (HeckeWeil.Money.flipEq _ _ q808) :); have q931 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q920 _ q918)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q927 q930) (@HeckeWeil.Money.weakenEq _ _ q805) :); have q932 := (HeckeWeil.Money.stepLL _ _ _ q909 (HeckeWeil.Money.stepLL _ _ _ q915 q931) :);
     have q948 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q945 q947 (@HeckeWeil.Money.flipEq _ _ q804) :); have q963 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q955 q959)
     (HeckeWeil.Money.payRight _ _ _ q954 _ q962) (@HeckeWeil.Money.flipEq _ _ q803) :); have q1077 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1071 q1076 q807 :); have q1090 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1084 q1089 q806 :);
     have q1102 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1096 q1101 q802 :); have q1107 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10178560000 _ _ q1094 _ (@HeckeWeil.Money.payRight 10178560000 _ _ q1052 _
     (@HeckeWeil.Money.payRight 10178560000 _ _ q1068 _ q907))) q1106 q801 :); have q1108 := (HeckeWeil.Money.stepTL _ _ _ q1090 (HeckeWeil.Money.stepLL _ _ _ q1102 q1107) :); have q1130 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1124
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1128 q1129) q796 :); have q1134 := (fun (q825 : 0 ≤ q789) => have q975 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.mulNN _ _ q823 q825) q810 :); have q976 := (HeckeWeil.Money.weakenEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q975) :); have q977 := (HeckeWeil.Money.stepLL _ _ _ q963 (HeckeWeil.Money.payLe _ _ _ _ _ _ q967 q974 q976) :); have q978 := (HeckeWeil.Money.stepLL _ _ _ q932
     (HeckeWeil.Money.stepLL _ _ _ q948 q977) :); have q989 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q988 q975) :); have q990 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q954 _ q973) q983
     (HeckeWeil.Money.weakenEq _ _ q989) :); have q1007 := (HeckeWeil.Money.protectCut _ q1006 (HeckeWeil.Money.protectCut _ q988 q975) q800 :); have q1024 := (HeckeWeil.Money.protectCut _ q1017
     (HeckeWeil.Money.protectCut _ q1023 q825 q809) :); have q1025 := (HeckeWeil.Money.protectCut _ q691 q1007 (HeckeWeil.Money.protectCut _ q1012 q1024) :); have q1026 := (HeckeWeil.Money.flipEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q1025) :); have q1027 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q996 (HeckeWeil.Money.payLeft _ _ _ q994 _ q1000) q1026 :); have q1035 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.oddSame q4 501) q1025 :); have q1036 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q777) q1035 :); have q1037 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q1036 q809) :);
     have q1038 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1032 q1034 (HeckeWeil.Money.flipEq _ _ q1037) :); have q1039 := (HeckeWeil.Money.stepLL _ _ _ q990 (HeckeWeil.Money.stepLL _ _ _ q1027 q1038) :);
     have q1046 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 3500 q1025) (HeckeWeil.Money.DB.mulPP _ _ q1036 q809) :); have q1047 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q1046) :);
     have q1048 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1042 q1034) (HeckeWeil.Money.payRight _ _ _ q1045 _ q1044) q1047 :); have q1062 := (HeckeWeil.Money.DB.mulLogP _ _ (q795 q824 q799 q1025 q798) :);
     have q1063 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1053 q1057) q1061 (HeckeWeil.Money.flipEq _ _ q1062) :); have q1078 := (HeckeWeil.Money.stepLT _ _ _ q1048
     (HeckeWeil.Money.stepLT _ _ _ q1063 q1077) :); have q1112 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ q1094 q838 (@HeckeWeil.Money.payLeft 20480000 _ q1052 _ q838
     (HeckeWeil.Money.payLeft _ _ _ q980 _ q1043))) (HeckeWeil.Money.payRight _ _ _ q1094 _ q1111) (HeckeWeil.Money.DB.logPosLt _ _ q1046 q810) :); have q1120 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1115 q1119
     (@HeckeWeil.Money.Bridge.cmpLe _ q19 q20 (HeckeWeil.Money.Bridge.right q19) _ q3 q34 (HeckeWeil.Money.Bridge.right q3) (q795 q824 q799 q1025 q798) q797) :); have q1131 := (HeckeWeil.Money.stepTL _ _ _ q1112
     (HeckeWeil.Money.stepLL _ _ _ q1120 q1130) :); have q1132 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1039 q1078) (HeckeWeil.Money.stepTT _ _ _ q1108 q1131) :); have q1133 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q905 q978) q1132 :); (HeckeWeil.Money.crash _ q1133 :) :); (HeckeWeil.Money.refuteLe _ _ q1134 :)
   let q1141 := HeckeWeil.Money.scale 0 q4
   let q1142 := HeckeWeil.Money.scale 100 q19
   let q1143 := q1142 + HeckeWeil.Money.scale 100 q257
   let q1144 := q210 + q1141 + q1143
   have q1145 := HeckeWeil.Money.payScale 1 1 q1144 (q217 + q1143) q4 (@HeckeWeil.Money.payLeft 1 _ q217 _ q4 (@HeckeWeil.Money.payRight 1 _ q209 q210 q4 (@HeckeWeil.Money.payLeaf 0 1 q4)))
   let q1146 := HeckeWeil.Money.scale 200 q3 + q1141
   have q1147 := HeckeWeil.Money.payScale 1 100 q1144 (q1146 + q1143) q3 (@HeckeWeil.Money.payLeft 100 _ _ q1143 q3 (@HeckeWeil.Money.payLeft 100 q210 _ q1141 q3 (@HeckeWeil.Money.payLeaf 100 100 q3)))
   have q1149 := HeckeWeil.Money.payRight _ _ _ q1142 _ (HeckeWeil.Money.payLeaf 0 100 q257)
   have q1150 := HeckeWeil.Money.payLeft _ _ _ q270 _ (HeckeWeil.Money.payLeaf 100 100 q19)
   let q1152 := HeckeWeil.Money.scale 200 q19 + q270
   have q1153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3) _ (HeckeWeil.Money.payLeaf 0 1 q4)
   have q1159 := fun (q1136 : q209 = q210) (q1137 : q257 = q19) (q1138 : 0 < q4) (q1139 : q3 ≤ q257) => have q1148 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1145 q1147 (HeckeWeil.Money.weakenEq _ _ q1136) :);
     have q1151 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1146 _ q1149) (HeckeWeil.Money.payRight _ _ _ q1146 _ q1150) (HeckeWeil.Money.weakenEq _ _ q1137) :); have q1154 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payZero 1 (q1146 + q1152)) (HeckeWeil.Money.payLeft _ _ _ q1152 _ q1153) q1138 :); have q1155 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 q217 _ _ q3 (@HeckeWeil.Money.payLeft 100 q210 _ q209 q3
     (@HeckeWeil.Money.payLeaf 100 100 q3))) (@HeckeWeil.Money.payRight 100 _ q1143 q217 q257 q1149) q1139 :); have q1158 := (fun (q1140 : q19 ≤ 0) => have q1156 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q19 _
     (@HeckeWeil.Money.payRight 100 _ q1152 _ q19 q1150) (@HeckeWeil.Money.payZero 100 _) q1140) q1155 :); have q1157 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1148 q1151) (HeckeWeil.Money.stepTL _ _ _ q1154 q1156) :);
     (HeckeWeil.Money.crash _ q1157 :) :); (HeckeWeil.Money.refuteLe _ _ q1158 :)
   have q1165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q1169 := fun (q1160 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1161 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1163 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q1160 :);
     have q1164 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
     (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q1161 :); have q1168 := (fun (q1162 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q1166 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q1165 q1162 :);
     have q1167 := (HeckeWeil.Money.stepTT _ _ _ q1163 (HeckeWeil.Money.stepTT _ _ _ q1164 q1166) :); (HeckeWeil.Money.crash _ q1167 :) :); (HeckeWeil.Money.refuteLt _ _ q1168 :)
   have q1170 := HeckeWeil.Money.protectCut _ q1169 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q1171 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q361 2) HeckeWeil.Money.DB.onePos q1170
   have q1172 := HeckeWeil.Money.stepTL _ _ _ q397 (HeckeWeil.Money.flipEq _ _ q306)
   have q1173 := HeckeWeil.Money.DB.logPosLe _ _ q1172 (HeckeWeil.Money.weakenEq _ _ q306)
   have q1174 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
   have q1175 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q507
   have q1176 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q163 _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 1002)
   have q1177 := HeckeWeil.Money.NormLemma.tr _ _ _ q1176 (HeckeWeil.Money.NormLemma.rpnat q4 1002)
   have q1178 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q163 (Nat.cast (OfNat.ofNat (nat_lit 1003)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 1003) q1177
   have q1179 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1178)
   have q1180 := HeckeWeil.Money.NormLemma.tr _ _ _ q1179 (HeckeWeil.Money.NormLemma.ticomm s q783)
   have q1181 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s (L u ^ 1003 :)) q1180
   have q1182 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q163 _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 3499)
   have q1183 := HeckeWeil.Money.NormLemma.tr _ _ _ q1182 (HeckeWeil.Money.NormLemma.rpnat q4 3499)
   have q1184 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q163 (Nat.cast (OfNat.ofNat (nat_lit 3500)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3500) q1183
   have q1185 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1181 q1184
   have q1186 := HeckeWeil.Money.NormLemma.tr _ _ _ q1185 (HeckeWeil.Money.NormLemma.ticomm q789 q811)
   have q1187 := HeckeWeil.Money.Translate.r_le (10 * widthV u s) q770 _ _ q1175 q1186
   have q1189 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1193 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q361 2) HeckeWeil.Money.DB.onePos q1170) (@HeckeWeil.Money.stepTL _ _ q18
     (@Real.exp_pos _) q335)
   have q1194 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q19) _ _ _ (HeckeWeil.Money.Bridge.right q3) q1193 q399
   have q1196 := fun (q769 : ¬10 * widthV u s ≤ q770) => have q1188 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1187 q769) :); have q1190 := (HeckeWeil.Money.protectCut _ q1135
     (HeckeWeil.Money.protectCut _ q1159) q1171 q399 q1173 (HeckeWeil.Money.DB.rpLog _ _ _ q287 q288) (HeckeWeil.Money.relax _ _ hs) q336 q1174 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl)
     (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one hs q1188 (@Real.log_exp _) q1189 (HeckeWeil.Money.DB.powLog q4 2000) (Real.log_inv q777)
     (HeckeWeil.Money.DB.powLog q4 1003) (HeckeWeil.Money.DB.powLog q4 3500) (HeckeWeil.Money.DB.evenNN q4 1750) (HeckeWeil.Money.DB.mulScale 99 0 q3) :); have q1191 := (HeckeWeil.Money.protectCut _ q794 q1190
     (HeckeWeil.Money.relax _ _ hs) :); have q1192 := (HeckeWeil.Money.protectCut _ q781 (HeckeWeil.Money.protectCut _ q787 q1191) :);
     (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q775 q1192) (HeckeWeil.Money.relax _ _ q1194) :)
   have q1197 := And.intro (Classical.byContradiction q768) (Classical.byContradiction q1196)
   exact And.intro (Classical.byContradiction q493) (And.intro (Classical.byContradiction q512) q1197))

set_option maxHeartbeats 4000000 in
lemma fek_fitsV (hs : 0 < s) :
    LocFitsV u (widthV u s) (u.lvl none) (s * u.L ^ 5) (torRadiusV u u.X) := by
  simp only [LocFitsV, lvl]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Param.r u.base)
   let q3 := q2 ^ 5
   let q4 := Real.log q3
   let q5 : ℝ := Nat.cast u.base.t
   let q6 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)
   let q7 := HeckeWeil.Money.scale 19999999995 q6
   have q8 := HeckeWeil.Money.payLeft _ _ _ q7 _ (HeckeWeil.Money.payLeaf 0 1 q4)
   let q9 := P u ^ 200000000
   let q10 := Real.log q9
   let q11 := Real.log (q2 ^ 100)
   let q12 := HeckeWeil.Money.scale 200000000 q11
   let q13 := HeckeWeil.Money.scale 1 q10 + q12
   let q14 := HeckeWeil.Money.scale 200000000 (Real.log (P u))
   let q15 := Real.log q2
   let q16 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5
   let q17 := HeckeWeil.Money.scale 19999999995 q16
   let q18 := q14 + (HeckeWeil.Money.scale 20000000000 q15 + q17)
   have q19 := HeckeWeil.Money.payRight _ _ _ q18 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q8)
   have q20 := HeckeWeil.Money.payRight _ _ _ q14 _ (@HeckeWeil.Money.payLeft 5 _ _ q17 q15 (@HeckeWeil.Money.payLeaf 20000000000 5 q15))
   let q21 := HeckeWeil.Money.scale 0 q4 + q7
   let q22 := q21 + q13
   let q23 := HeckeWeil.Money.scale 20000000005 q15 + q17
   let q24 := q14 + q23 + q22
   have q25 := HeckeWeil.Money.payScale 1 5 (q18 + q22) q24 q15 (HeckeWeil.Money.payLeft _ _ _ q22 _ q20)
   have q26 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q2 5)
   let q27 := HeckeWeil.Money.scale 0 (Real.log (P u))
   let q28 := q27 + q23
   have q29 := HeckeWeil.Money.payScale 1 200000000 (q28 + q22) q24 (Real.log (P u)) (@HeckeWeil.Money.payLeft 200000000 _ _ q22 _ (@HeckeWeil.Money.payLeft 200000000 _ q14 q23 _ (@HeckeWeil.Money.payLeaf 0 200000000 _)))
   have q30 := HeckeWeil.Money.payRight _ _ _ q28 _ (@HeckeWeil.Money.payRight 1 q13 _ q21 q10 (@HeckeWeil.Money.payLeft 1 _ _ q12 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
   have q31 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (P u) 200000000)
   have q32 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q19 q25 q26) (HeckeWeil.Money.payLe _ _ _ _ _ _ q29 q30 q31)
   let q33 := HeckeWeil.Money.scale 2 q10
   let q34 := q21 + (q33 + q12)
   have q35 := HeckeWeil.Money.payLeft _ _ _ q34 _ (@HeckeWeil.Money.payRight 20000000000 _ q23 q27 q15 (@HeckeWeil.Money.payLeft 20000000000 _ _ q17 q15 (@HeckeWeil.Money.payLeaf 5 20000000000 q15)))
   let q36 := HeckeWeil.Money.scale 5 q15
   let q37 := q27 + (q36 + q17)
   have q38 := HeckeWeil.Money.payScale 200000000 100 (q37 + q34) (q28 + q34) q15 q35
   have q39 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payLeaf 200000000 200000000 q11)
   have q40 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q21 _ q39)
   have q41 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q2 100)
   have q42 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payLeaf 0 19999999995 q16)
   let q43 := q33 + HeckeWeil.Money.scale 400000000 q11
   let q44 := q21 + q43
   have q45 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q42)
   have q46 := HeckeWeil.Money.payLeaf 19999999995 19999999995 q6
   have q47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4) _ q46
   let q48 := HeckeWeil.Money.scale 0 q16
   have q49 := HeckeWeil.Money.payRight _ _ _ (q27 + (q36 + q48)) _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q47)
   have q50 := HeckeWeil.Money.NormLemma.ticomm q5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q51 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q52 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q50 q51)
   have q53 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q38 q40 q41) (HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q49 q52)
   have q54 := HeckeWeil.Money.payLeft _ _ _ q44 _ (@HeckeWeil.Money.payRight 19999999995 _ _ q27 q15 (@HeckeWeil.Money.payLeft 19999999995 q36 _ q48 q15 (@HeckeWeil.Money.payLeaf 5 19999999995 q15)))
   have q55 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q56 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
   have q57 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q56
   have q58 := HeckeWeil.Money.Translate.yes _ _ q57 (Param.r_eq u.base)
   have q59 := HeckeWeil.Money.DB.logPosLe _ _ q55 (HeckeWeil.Money.flipEq _ _ q58)
   have q60 := HeckeWeil.Money.stepTL _ _ _ q55 (HeckeWeil.Money.flipEq _ _ q58)
   have q61 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _
     (HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q2 99))
   have q62 := HeckeWeil.Money.Translate.r_le _ _ _ _ q61 (HeckeWeil.Money.NormLemma.rr (P u))
   have q63 := HeckeWeil.Money.Translate.yes _ _ q62 (@And.left _ _ (@P_bounds u))
   have q64 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q60) q63
   let q65 := HeckeWeil.Money.scale 20000000000 q15 + q48
   have q66 := HeckeWeil.Money.payRight _ _ _ (q27 + q65) _ (HeckeWeil.Money.payRight _ _ _ q21 _ q39)
   have q67 := HeckeWeil.Money.payLeaf 0 200000000 (Real.log (P u))
   have q68 := HeckeWeil.Money.payLeft 200000000 (q27 + q65) (q14 + q65) q34 (Real.log (P u)) (HeckeWeil.Money.payLeft _ _ _ q65 _ q67)
   have q69 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q49 q54 q59) (HeckeWeil.Money.payLe _ _ _ _ _ _ q66 q68 q64)
   have q78 := fun (q70 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q71 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q73 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q70 :); have q74 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q71 :); have q77 := (fun (q72 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q75 := (HeckeWeil.Money.stepTL _ _ _ q74 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q72) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q73 q75) :) :);
     (HeckeWeil.Money.refuteLe _ _ q77 :)
   have q79 := HeckeWeil.Money.protectCut _ q78 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q80 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q81 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q82 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q81
   have q83 := HeckeWeil.Money.NormLemma.tr _ _ _ q82 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q84 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q83
   have q85 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q84) (HeckeWeil.Money.NormLemma.rr q5)
   have q86 := HeckeWeil.Money.Translate.yes _ _ q85 (Param.t_big u.base)
   have q87 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q86
   have q88 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 19999999995 _) (@HeckeWeil.Money.payLeft 19999999995 _ q18 q34 q16 (@HeckeWeil.Money.payRight 19999999995 q65 _ q14 q16
     (@HeckeWeil.Money.payRight 19999999995 q48 q17 _ q16 (HeckeWeil.Money.payLeaf 0 19999999995 q16)))) (HeckeWeil.Money.DB.mulPP _ _ q79 q87)
   have q89 := HeckeWeil.Money.payRight _ _ _ q18 _ (@HeckeWeil.Money.payRight 1 q13 _ q21 q10 (@HeckeWeil.Money.payLeft 1 _ q33 q12 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
   have q90 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q60) q63
   let q92 : ℝ := Nat.cast (D u)
   have q95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q92) _ (HeckeWeil.Money.payLeaf 0 1 q9)
   have q96 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q95
   have q97 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q9) _ (HeckeWeil.Money.payLeaf 1 1 q92)
   have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q97
   have q103 := fun (q91 : q92 = q9) (q93 : q92 ≤ q3) => have q99 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q96 q98 (HeckeWeil.Money.flipEq _ _ q91) :); have q102 := (fun (q94 : q3 < q9) => have q100 := (HeckeWeil.Money.stepTL _ _ _
     (@HeckeWeil.Money.payLt 0 _ _ _ q3 q9 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3)) (@HeckeWeil.Money.payRight 1 _ _ _ q9 (@HeckeWeil.Money.payRight 1 _ _ _ q9 (HeckeWeil.Money.payLeaf 0 1 q9))) q94)
     (@HeckeWeil.Money.payLe 1 _ _ _ q92 q3 (@HeckeWeil.Money.payRight 1 _ _ _ q92 (@HeckeWeil.Money.payLeft 1 _ _ _ q92 (HeckeWeil.Money.payLeaf 1 1 q92))) (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3)) q93) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q99 q100) :) :); (HeckeWeil.Money.refuteLt _ _ q102 :)
   have q104 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
   have q105 := HeckeWeil.Money.NormLemma.tr _ _ _ q104 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999999)
   have q106 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) B) q105
   have q107 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q92) q106
   have q108 := HeckeWeil.Money.Translate.yes _ _ q107 (D_real u)
   have q109 := HeckeWeil.Money.Translate.rpowN (Nat.cast (r u)) 5
   have q110 := HeckeWeil.Money.NormLemma.tr _ _ _ q109 (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 4))
     (@HeckeWeil.Money.NormLemma.rpnat q2 4))
   have q111 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow (r u) 5) q110
   have q112 := HeckeWeil.Money.Translate.n_lt (dF u) _ _ _ q111 (HeckeWeil.Money.NormLemma.rr q92)
   have q117 := fun (q1 : ¬dF u < D u) => have q113 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q112 q1) :); have q114 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q9) _ _ _
     (HeckeWeil.Money.Bridge.right q3) (HeckeWeil.Money.DB.evenPos _ 200000000 q90) (HeckeWeil.Money.protectCut _ q103 q108 q113) :); have q115 := (HeckeWeil.Money.stepTL _ _ _ q88 (HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q19 q114) :);
     have q116 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q32 q53) (HeckeWeil.Money.stepLT _ _ _ q69 q115) :); (HeckeWeil.Money.crash _ q116 :)
   let q120 := HeckeWeil.Money.NormLemma.qp 99 0 * q15
   let q121 := q120 ^ 2000
   let q122 := q121 * s
   have q127 := fun (q119 : q122 < 0) (q123 : 0 ≤ q121) => have q126 := (fun (q124 : 0 ≤ s) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q123 q124) q119 :); (HeckeWeil.Money.refuteLe _ _ q126 :)
   have q128 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q120 (@HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ _ (@HeckeWeil.Money.NormLemma.rr q15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q15 _)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q129 := HeckeWeil.Money.NormLemma.tr _ _ _ q128 (HeckeWeil.Money.NormLemma.rpnat q120 1999)
   let q130 := q15 * 100
   have q131 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q130 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2000) q129
   have q132 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q131
   have q133 := HeckeWeil.Money.NormLemma.tr _ _ _ q132 (HeckeWeil.Money.NormLemma.ticomm s q121)
   have q134 := HeckeWeil.Money.Translate.r_le _ (widthV u s) _ _ (HeckeWeil.Money.NormLemma.rr 0) q133
   have q138 := fun (q118 : ¬0 ≤ widthV u s) => have q135 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q134 q118) :); have q136 := (HeckeWeil.Money.protectCut _ q127 q135 (HeckeWeil.Money.DB.evenNN q120 1000) :);
     (HeckeWeil.Money.badPair _ _ q136 (HeckeWeil.Money.relax _ _ hs) :)
   let q140 := L u ^ 2000
   have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000226448387279610761157898826756833655214047232 1) _
     (HeckeWeil.Money.payLeaf 0 1109120 q15)
   let q142 := Real.log (Nat.cast (R u))
   let q143 := HeckeWeil.Money.scale 221824 q142
   let q144 := q143 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497482997760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q145 := HeckeWeil.Money.scale 221824 q4
   let q146 := Real.log q15
   let q147 := HeckeWeil.Money.scale 226448387279610761157898826756833655214047232 q146
   let q148 := q145 + q147
   let q149 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log 1) + q148
   let q150 := Real.log q120
   let q151 := HeckeWeil.Money.scale 532377600 q150
   let q152 := q120 ^ 400
   let q153 := Real.log q152
   let q154 := q151 + (HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 221824 q153)
   let q155 := q149 + q154
   have q156 := HeckeWeil.Money.payLeft _ _ _ q155 _ (HeckeWeil.Money.payLeft _ _ _ q144 _ q141)
   let q157 := Nat.cast (R u) * q2
   let q158 := Real.log q157
   let q159 := HeckeWeil.Money.scale 221824 q158
   let q160 := q152 * q157
   let q161 := Real.log q160
   let q162 := HeckeWeil.Money.scale 221824 q161
   let q163 := Real.log q160⁻¹
   let q164 := HeckeWeil.Money.scale 221824 q163
   let q165 := q159 + (q162 + q164)
   let q166 := q3⁻¹
   let q167 := Real.log q166
   let q168 := HeckeWeil.Money.scale 221824 q167
   let q169 := Real.log q121
   let q170 := HeckeWeil.Money.scale 221824 q169
   let q171 := q166 * q121
   let q172 := Real.log q171
   let q173 := HeckeWeil.Money.scale 221824 q172
   let q174 := q170 + q173
   let q175 := q168 + q174
   let q176 := q165 + q175
   let q177 := Real.log q16
   let q178 := HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 q177
   let q179 := Real.log q5
   let q180 := HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 q179
   let q181 := q178 + q180
   let q182 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q181
   let q183 := q182 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 532377600 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q184 := q176 + q183
   let q185 := HeckeWeil.Money.scale 0 q15
   let q186 := HeckeWeil.Money.scale 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000226448387279610761157898826756833655214047232 1 + q185 + q144
   let q187 := HeckeWeil.Money.scale 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000226448387279610761157898826756833655214047232 1 + HeckeWeil.Money.scale 1109120 q15
   let q188 := q187 + q144 + q155 + q184
   have q189 := HeckeWeil.Money.payScale 221824 5 (q186 + q155 + q184) q188 q15 (HeckeWeil.Money.payLeft _ _ _ q184 _ q156)
   have q190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log 1)) _
     (@HeckeWeil.Money.payLeft 221824 q145 _ q147 q4 (@HeckeWeil.Money.payLeaf 221824 221824 q4))
   have q191 := HeckeWeil.Money.payRight _ _ _ q186 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q190)
   have q192 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q2 5)
   have q193 := HeckeWeil.Money.payLe _ _ _ _ _ _ q189 (HeckeWeil.Money.payLeft _ _ _ q184 _ q191) q192
   have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 221824 q153)
   let q195 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log 1) + (HeckeWeil.Money.scale 443648 q4 + q147)
   have q196 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q151 _ q194)
   have q197 := HeckeWeil.Money.payLeft _ _ _ q184 _ (HeckeWeil.Money.payRight _ _ _ q186 _ q196)
   let q198 := HeckeWeil.Money.scale 0 q153
   let q199 := HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q198
   have q200 := HeckeWeil.Money.payLeft _ _ _ q199 _ (HeckeWeil.Money.payLeaf 532377600 88729600 q150)
   have q201 := HeckeWeil.Money.payRight _ _ _ q186 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q200)
   let q202 := q151 + q199
   let q203 := HeckeWeil.Money.scale 621107200 q150 + q199
   let q204 := q186 + (q195 + q203)
   have q205 := HeckeWeil.Money.payScale 221824 400 (q186 + (q195 + q202) + q184) (q204 + q184) q150 (HeckeWeil.Money.payLeft _ _ _ q184 _ q201)
   have q206 := HeckeWeil.Money.payLe _ _ _ _ _ _ q197 q205 (@HeckeWeil.Money.weakenEq q153 _ (@HeckeWeil.Money.DB.powLog q120 400))
   have q207 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payLeaf 221824 221824 q161)
   have q208 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q159 _ q207)
   have q209 := HeckeWeil.Money.payRight _ _ _ q204 _ (HeckeWeil.Money.payLeft _ _ _ q183 _ q208)
   let q210 := HeckeWeil.Money.scale 443648 q161
   have q211 := HeckeWeil.Money.payRight _ _ _ q210 _ (HeckeWeil.Money.payLeaf 221824 221824 q163)
   have q212 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q159 _ q211)
   have q213 := HeckeWeil.Money.payRight _ _ _ q204 _ (HeckeWeil.Money.payLeft _ _ _ q183 _ q212)
   have q214 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q209) q213 (@HeckeWeil.Money.flipEq q163 _ (@Real.log_inv q160))
   have q215 := HeckeWeil.Money.stepLL _ _ _ q193 (HeckeWeil.Money.stepLL _ _ _ q206 q214)
   let q216 := HeckeWeil.Money.scale 443648 q163
   let q217 := q210 + q216
   let q218 := q159 + q217
   have q219 := HeckeWeil.Money.payRight _ _ _ q218 _ (@HeckeWeil.Money.payLeft 221824 _ q168 q174 q167 (@HeckeWeil.Money.payLeaf 0 221824 q167))
   have q220 := HeckeWeil.Money.payRight _ _ _ q204 _ (HeckeWeil.Money.payLeft _ _ _ q183 _ q219)
   let q221 := HeckeWeil.Money.scale 0 q167
   have q222 := HeckeWeil.Money.payLeft _ _ _ (q218 + (q221 + q174) + q183) _ (@HeckeWeil.Money.payRight 221824 _ _ q186 q4 (@HeckeWeil.Money.payLeft 221824 q149 q195 q203 q4 q190))
   have q223 := HeckeWeil.Money.payLe _ _ _ _ _ _ q220 (HeckeWeil.Money.payNeg _ _ _ _ q222) (@HeckeWeil.Money.weakenEq q167 _ (@Real.log_inv q3))
   have q224 := HeckeWeil.Money.payRight _ _ _ q218 _ (@HeckeWeil.Money.payRight 221824 _ q174 q221 q169 (@HeckeWeil.Money.payLeft 221824 _ q170 q173 q169 (@HeckeWeil.Money.payLeaf 0 221824 q169)))
   let q225 := q186 + (q149 + q203)
   have q226 := HeckeWeil.Money.payRight _ _ _ q225 _ (HeckeWeil.Money.payLeft _ _ _ q183 _ q224)
   have q227 := HeckeWeil.Money.payRight _ _ _ q186 _ (@HeckeWeil.Money.payRight 443648000 q203 _ q149 q150 (@HeckeWeil.Money.payLeft 443648000 _ _ q199 q150 (@HeckeWeil.Money.payLeaf 621107200 443648000 q150)))
   let q228 := HeckeWeil.Money.scale 0 q169
   let q229 := q221 + (q228 + q173)
   let q230 := q218 + q229
   let q231 := q230 + q183
   let q232 := HeckeWeil.Money.scale 1064755200 q150
   let q233 := q232 + q199
   let q234 := q149 + q233
   let q235 := q186 + q234 + q231
   have q236 := HeckeWeil.Money.payScale 221824 2000 (q225 + q231) q235 q150 (HeckeWeil.Money.payLeft _ _ _ q231 _ q227)
   have q237 := HeckeWeil.Money.payLe _ _ _ _ _ _ q226 q236 (@HeckeWeil.Money.weakenEq q169 _ (@HeckeWeil.Money.DB.powLog q120 2000))
   have q238 := HeckeWeil.Money.payLeaf 226448387279610761157898826756833655214047232 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q239 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q238)
   have q240 := HeckeWeil.Money.payLeft _ _ _ q231 _ (HeckeWeil.Money.payLeft _ _ _ q234 _ q239)
   let q241 := HeckeWeil.Money.scale 226448387279610761157898826756833655214047232 1 + q185
   let q242 := q241 + q144
   let q243 := q242 + q234
   let q244 := q243 + q231
   have q245 := HeckeWeil.Money.payScale 226448387279610761157898826756833654681669632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q244 q235 1 q240
   have q246 := HeckeWeil.Money.payLeaf 226448387279610761157898826756833654681669632 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497482997760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q246
   have q248 := HeckeWeil.Money.payRight _ _ _ q241 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q247)
   have q249 := HeckeWeil.Money.payLeft _ _ _ q231 _ (HeckeWeil.Money.payLeft _ _ _ q234 _ q248)
   have q250 := HeckeWeil.Money.payScale 226448387279610761157898826756833654681669632 1 q244 (q241 + (q143 + (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497482997760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q234 + q231) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q249
   have q251 := HeckeWeil.Money.payLe _ _ _ _ _ _ q245 q250 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q252 := HeckeWeil.Money.stepLL _ _ _ q223 (HeckeWeil.Money.stepLL _ _ _ q237 q251)
   have q253 := HeckeWeil.Money.payLeaf 226448387279610761157898826756833654681669632 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q254 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q253
   have q255 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q254)
   have q256 := HeckeWeil.Money.payLe _ _ _ _ _ _ q249 (HeckeWeil.Money.payRight _ _ _ q243 _ q255) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q257 := HeckeWeil.Money.payLeaf 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 226448387279610761157898826756833654149292032
     (Real.log 1)
   have q258 := HeckeWeil.Money.payLeft _ _ _ q233 _ (HeckeWeil.Money.payLeft _ _ _ q148 _ q257)
   let q259 := q230 + (q182 + (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 532377600 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q260 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q242 _ q258)
   have q261 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 226448387279610761157898826756833654149292032 _) q260 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   let q262 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971567725887733534257871688625016623266211866686 (Real.log 1) + q148
   have q263 := HeckeWeil.Money.payRight _ _ _ q262 _ (@HeckeWeil.Money.payRight 532377600 _ q199 q232 _ (@HeckeWeil.Money.payLeft 532377600 _ _ q198 _ (@HeckeWeil.Money.payLeaf 0 532377600 _)))
   have q264 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q242 _ q263)
   have q265 := HeckeWeil.Money.payLeaf 532377600 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q266 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q265
   have q267 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q266
   have q268 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q267)
   let q269 := q232 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q198)
   let q270 := q262 + q269
   let q271 := q242 + q270
   let q272 := q182 + (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q273 := q230 + q272
   let q274 := q271 + q273
   have q275 := HeckeWeil.Money.payScale 532377600 1 (q271 + q259) q274 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q271 _ q268)
   have q276 := HeckeWeil.Money.payLeaf 532377600 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1064755200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q276
   have q278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q277
   have q279 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q278)
   have q280 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q275 (HeckeWeil.Money.payRight _ _ _ q271 _ q279)
   have q281 := HeckeWeil.Money.payLe _ _ _ _ _ _ q264 q280 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q282 := HeckeWeil.Money.stepLL _ _ _ q256 (HeckeWeil.Money.stepLL _ _ _ q261 q281)
   have q283 := HeckeWeil.Money.payLeaf 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497482997760000 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q283
   have q285 := HeckeWeil.Money.payRight _ _ _ q241 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q284)
   have q286 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payLeft _ _ _ q270 _ q285)
   let q287 := q241 + (q143 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497484062515200
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q288 := HeckeWeil.Money.payScale 532377600 2 q274 (q287 + q270 + q273) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q286
   have q289 := HeckeWeil.Money.payRight _ _ _ q287 _ (@HeckeWeil.Money.payLeft 532377600 q262 _ q269 _ (@HeckeWeil.Money.payLeft 532377600 _ _ q148 _
     (@HeckeWeil.Money.payLeaf 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971567725887733534257871688625016623266211866686 532377600 _)))
   have q290 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q288 (HeckeWeil.Money.payLeft _ _ _ q273 _ q289)
   have q291 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q271 _ q279) q290 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q292 := HeckeWeil.Money.payLeft _ _ _ q272 _ (@HeckeWeil.Money.payLeft 221824 _ q218 q229 q158 (@HeckeWeil.Money.payLeft 221824 _ q159 q217 q158 (@HeckeWeil.Money.payLeaf 0 221824 q158)))
   let q293 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971567725887733534257871688625016623266744244286 (Real.log 1) + q148
   let q294 := q293 + q269
   have q295 := HeckeWeil.Money.payRight _ _ _ (q287 + q294) _ q292
   have q296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497484062515200
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 221824 221824 q142)
   have q297 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payRight _ _ _ q241 _ q296)
   let q298 := HeckeWeil.Money.scale 0 q158
   let q299 := q298 + q217
   let q300 := q299 + q229 + q272
   have q301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833655214047232 1) _ (HeckeWeil.Money.payLeaf 0 221824 q15)
   let q302 := HeckeWeil.Money.scale 443648 q142
   let q303 := q302 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497484062515200
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q304 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payLeft _ _ _ q303 _ q301)
   have q305 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q300 _ q297) (HeckeWeil.Money.payLeft _ _ _ q300 _ q304)
   have q306 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u)))
   have q307 := HeckeWeil.Money.Translate.yes _ _ q306 (And.right (@And.right _ _ (@R_bounds u)))
   have q308 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q307
   have q309 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u))) (HeckeWeil.Money.NormLemma.rr q2)
   have q310 := HeckeWeil.Money.Translate.yes _ _ q309 (And.left (@And.right _ _ (@R_bounds u)))
   have q311 := HeckeWeil.Money.DB.mulPP _ _ q308 (HeckeWeil.Money.stepTL _ _ _ q308 q310)
   have q312 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q311)
   have q313 := HeckeWeil.Money.payRight _ _ _ q299 _ (@HeckeWeil.Money.payRight 221824 _ _ q221 q172 (@HeckeWeil.Money.payRight 221824 _ q173 q228 q172 (@HeckeWeil.Money.payLeaf 0 221824 q172)))
   let q314 := HeckeWeil.Money.scale 226448387279610761157898826756833655214047232 1 + HeckeWeil.Money.scale 221824 q15
   let q315 := q314 + q303
   let q316 := q315 + q294
   have q317 := HeckeWeil.Money.payRight _ _ _ q316 _ (HeckeWeil.Money.payLeft _ _ _ q272 _ q313)
   let q318 := HeckeWeil.Money.scale 0 q172
   have q319 := HeckeWeil.Money.payLeft 221824 q221 q168 (q228 + q318) q167 (HeckeWeil.Money.payLeaf 0 221824 q167)
   have q320 := HeckeWeil.Money.payLeft _ _ _ q272 _ (HeckeWeil.Money.payRight _ _ _ q299 _ q319)
   have q321 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeaf 0 221824 q169)
   have q322 := HeckeWeil.Money.payRight 221824 (q228 + q318) (q170 + q318) q168 q169 q321
   have q323 := HeckeWeil.Money.payLeft _ _ _ q272 _ (HeckeWeil.Money.payRight _ _ _ q299 _ q322)
   have q324 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q316 _ q320) (HeckeWeil.Money.payRight _ _ _ q316 _ q323)
   have q325 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u)))
   have q326 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
   have q327 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q120 200) (HeckeWeil.Money.DB.mulNN _ _ q325 q326)
   have q328 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q160) q327
   have q329 := HeckeWeil.Money.Translate.rdiv q140 (Nat.cast (dF u))
   have q330 := HeckeWeil.Money.NormLemma.tr _ (q140 * (Nat.cast (r u ^ 5))⁻¹ :) _ q329 (@HeckeWeil.Money.NormLemma.tr _ _ q171 (@HeckeWeil.Money.NormLemma.co₂ _ q140 q121 _ q166 q131 (@HeckeWeil.Money.NormLemma.co _ _ q3 q111))
     (@HeckeWeil.Money.NormLemma.ticomm q121 q166))
   have q331 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q130 _ q120 (@HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ _ (@HeckeWeil.Money.NormLemma.rr q15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q15 _)) (HeckeWeil.Money.NormLemma.qp_nat 399)
   have q332 := HeckeWeil.Money.NormLemma.tr _ _ _ q331 (HeckeWeil.Money.NormLemma.rpnat q120 399)
   have q333 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q130 (Nat.cast (OfNat.ofNat (nat_lit 400)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 400) q332
   have q334 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q157) q333
   have q335 := HeckeWeil.Money.NormLemma.tr _ _ _ q334 (HeckeWeil.Money.NormLemma.ticomm q157 q152)
   have q336 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q335)
   have q337 := HeckeWeil.Money.NormLemma.tr _ _ _ q336 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q338 := HeckeWeil.Money.Translate.rdiv 1 (Nat.cast (R u) * X u * L u ^ 400 :)
   have q339 := HeckeWeil.Money.NormLemma.tr _ (1 * (q157 * L u ^ 400)⁻¹ :) _ q338 q337
   have q340 := HeckeWeil.Money.Translate.r_le _ (torRadiusV u (X u)) _ _ q330 q339
   have q347 := HeckeWeil.Money.payRight _ _ _ q315 _ (@HeckeWeil.Money.payRight 532377600 _ q269 q293 q150 (@HeckeWeil.Money.payLeft 532377600 q151 q232 _ q150 (@HeckeWeil.Money.payLeaf 532377600 532377600 q150)))
   let q348 := q168 + (q170 + q318)
   let q349 := q299 + q348 + q272
   have q350 := HeckeWeil.Money.payRight _ _ _ q293 _ (@HeckeWeil.Money.payRight 532377600 _ q199 q151 _ (@HeckeWeil.Money.payLeft 532377600 _ _ q198 _ (@HeckeWeil.Money.payLeaf 0 532377600 _)))
   have q351 := HeckeWeil.Money.payLeft _ _ _ q349 _ (HeckeWeil.Money.payRight _ _ _ q315 _ q350)
   have q352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971567725887733534257871688625016623266744244286 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 532377600 q147 _ q145 q146 (@HeckeWeil.Money.payLeaf 226448387279610761157898826756833655214047232 532377600 q146))
   have q353 := HeckeWeil.Money.payRight _ _ _ q315 _ (HeckeWeil.Money.payLeft _ _ _ q202 _ q352)
   have q354 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q351 (HeckeWeil.Money.payLeft _ _ _ q349 _ q353)
   have q360 := fun (q355 : 0 < q121) (q356 : 0 ≤ q120) => have q359 := (fun (q357 : q120 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1999 q356 q357) q355 :); (HeckeWeil.Money.refuteLe _ _ q359 :)
   have q366 := fun (q361 : 0 < q171) (q362 : 0 ≤ q166) => have q365 := (fun (q363 : q121 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q362 q363) q361 :); (HeckeWeil.Money.refuteLe _ _ q365 :)
   have q367 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q3) (HeckeWeil.Money.Translate.nn _ _ q111)
   let q370 := HeckeWeil.Money.scale 1 q120
   let q371 := HeckeWeil.Money.scale 100 q15
   let q376 := HeckeWeil.Money.scale 100 q142 + HeckeWeil.Money.scale 100 (Real.log 1)
   let q377 := q185 + q370 + q376
   let q378 := q371 + q370
   have q379 := HeckeWeil.Money.payScale 1 100 q377 (q378 + q376) q15 (@HeckeWeil.Money.payLeft 100 _ _ _ q15 (@HeckeWeil.Money.payLeft 100 q185 q371 q370 q15 (@HeckeWeil.Money.payLeaf 0 100 q15)))
   let q380 := HeckeWeil.Money.scale 2 q120
   let q381 := q185 + q380
   let q382 := q381 + q376
   have q383 := HeckeWeil.Money.payScale 1 1 q377 q382 q120 (@HeckeWeil.Money.payLeft 1 _ _ q376 q120 (@HeckeWeil.Money.payRight 1 q370 _ q185 q120 (@HeckeWeil.Money.payLeaf 1 1 q120)))
   have q385 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q142) _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))
   have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 100 100 q142)
   have q389 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payLeaf 0 100 q15)
   have q390 := HeckeWeil.Money.payLeft 100 q381 (q371 + q380) q376 q15 q389
   have q396 := fun (q369 : q370 = q371) (q372 : Real.log 1 = 0) (q373 : Real.log 1 ≤ q142) (q374 : q142 ≤ q15) => have q384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q379 q383 (HeckeWeil.Money.flipEq _ _ q369) :);
     have q386 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 q382) (HeckeWeil.Money.payRight _ _ _ q381 _ q385) (HeckeWeil.Money.flipEq _ _ q372) :); have q387 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q381 _ q385) (@HeckeWeil.Money.payRight 100 q376 _ q381 q142 (@HeckeWeil.Money.payLeft 100 _ _ _ q142 (@HeckeWeil.Money.payLeaf 100 100 q142))) q373 :); have q391 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q381 _ q388) q390 q374 :); have q395 := (fun (q375 : q120 < 0) => have q392 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q378 _ q376 q120
     (@HeckeWeil.Money.payRight 1 q370 q380 q371 q120 (@HeckeWeil.Money.payLeaf 1 1 q120))) (@HeckeWeil.Money.payZero 1 _) q375 :); have q393 := (HeckeWeil.Money.stepLT _ _ _ q387 (HeckeWeil.Money.stepLT _ _ _ q391 q392) :);
     have q394 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q384 q386) q393 :); (HeckeWeil.Money.crash _ q394 :) :); (HeckeWeil.Money.refuteLt _ _ q395 :)
   have q397 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q307
   have q398 := HeckeWeil.Money.protectCut _ q396 (HeckeWeil.Money.DB.mulScale 99 0 q15) Real.log_one q397 (HeckeWeil.Money.DB.logPosLe _ _ q308 q310)
   have q401 := HeckeWeil.Money.payLeft _ _ _ q272 _ (@HeckeWeil.Money.payLeft 221824 _ q299 q348 q161 (@HeckeWeil.Money.payRight 221824 _ q217 q298 q161 (@HeckeWeil.Money.payLeft 221824 q162 q210 q216 q161
     (HeckeWeil.Money.payLeaf 221824 221824 q161))))
   let q402 := q145 + HeckeWeil.Money.scale 226448387279610761157898826756833655746424832 q146
   let q403 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971567725887733534257871688625016623266744244286 (Real.log 1) + q402
   have q404 := HeckeWeil.Money.payRight _ _ _ (q315 + (q403 + q202)) _ q401
   let q405 := q162 + q216
   have q406 := HeckeWeil.Money.payLeft _ _ _ q405 _ (HeckeWeil.Money.payLeaf 0 221824 q158)
   have q407 := HeckeWeil.Money.payLeft _ _ _ q272 _ (HeckeWeil.Money.payLeft _ _ _ q348 _ q406)
   let q408 := q403 + q154
   let q409 := q315 + q408
   have q410 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 221824 _ _ _ q153 (@HeckeWeil.Money.payRight 221824 _ _ q315 q153 (@HeckeWeil.Money.payRight 221824 q202 q154 q403 q153
     (HeckeWeil.Money.payRight _ _ _ q151 _ q194)))) (HeckeWeil.Money.payRight _ _ _ q409 _ q407)
   have q414 := HeckeWeil.Money.payLeaf 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 226448387279610761157898826756833654681669632
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q415 := HeckeWeil.Money.scale 0 q179
   have q416 := HeckeWeil.Money.payLeft _ _ _ (q178 + q415) _ q414
   have q417 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q416
   let q418 := q159 + q405 + q348
   have q419 := HeckeWeil.Money.payRight _ _ _ q409 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q417)
   have q420 := HeckeWeil.Money.payLeaf 0 226448387279610761157898826756833654681669632 q179
   have q421 := HeckeWeil.Money.payRight 226448387279610761157898826756833654681669632 (q178 + q415) q181
     (HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q179
     (HeckeWeil.Money.payRight _ _ _ q178 _ q420)
   have q422 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q421
   have q423 := HeckeWeil.Money.payRight _ _ _ q409 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q422)
   have q424 := HeckeWeil.Money.payLeaf 226448387279610761157898826756833654681669632 226448387279610761157898826756833654681669632 q177
   have q425 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q415 _ q424)
   have q426 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q425
   have q427 := HeckeWeil.Money.payRight _ _ _ q409 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q426)
   let q430 := q120 ^ HeckeWeil.Money.NormLemma.qp 8 9
   have q435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q16) _ (HeckeWeil.Money.payLeaf 0 1 q6)
   let q436 := HeckeWeil.Money.scale 1 q142
   let q437 := HeckeWeil.Money.scale 1 q15
   let q438 := HeckeWeil.Money.scale 1 q430
   let q439 := q437 + q438
   have q440 := HeckeWeil.Money.payRight _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q436 _ q435)
   let q441 := HeckeWeil.Money.scale 0 q6
   have q442 := HeckeWeil.Money.payLeft _ _ _ q441 _ (HeckeWeil.Money.payLeaf 1 1 q16)
   have q443 := HeckeWeil.Money.payRight _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q436 _ q442)
   have q445 := HeckeWeil.Money.payRight _ _ _ q437 _ (HeckeWeil.Money.payLeaf 0 1 q430)
   let q446 := HeckeWeil.Money.scale 2 q16 + q441
   have q447 := HeckeWeil.Money.payLeft _ _ _ (q436 + q446) _ q445
   have q448 := HeckeWeil.Money.payLeft _ _ _ q446 _ (HeckeWeil.Money.payLeaf 1 1 q142)
   have q449 := HeckeWeil.Money.payRight 1 (q436 + q446) (HeckeWeil.Money.scale 2 q142 + q446) (q437 + HeckeWeil.Money.scale 0 q430) q142 q448
   have q457 := fun (q428 : q6 = q16) (q429 : q430 ≤ q142) (q431 : q142 ≤ q15) (q432 : 0 < q430) (q433 : q15 ≤ q6) => have q444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q440 q443 (HeckeWeil.Money.weakenEq _ _ q428) :);
     have q450 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q449 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeft 1 q437 _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15))) q431 :); have q451 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q447 q449 q429) q450 :); have q452 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q439 _ _ q15 (@HeckeWeil.Money.payLeft 1 q437 _ q438 q15
     (@HeckeWeil.Money.payLeaf 1 1 q15))) q440 q433 :); have q456 := (fun (q434 : q16 ≤ 0) => have q453 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q16 _ (@HeckeWeil.Money.payRight 1 _ _ _ q16
     (HeckeWeil.Money.payRight _ _ _ q436 _ q442)) (@HeckeWeil.Money.payZero 1 _) q434) q452 :); have q454 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q430 (@HeckeWeil.Money.payZero 1 _)
     (@HeckeWeil.Money.payLeft 1 _ _ _ q430 (@HeckeWeil.Money.payRight 1 _ q438 _ q430 (HeckeWeil.Money.payLeaf 0 1 q430))) q432) q453 :); have q455 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q444 q451) q454 :);
     (HeckeWeil.Money.crash _ q455 :) :); (HeckeWeil.Money.refuteLe _ _ q456 :)
   have q458 := (by norm_num : (@Eq ℝ (Nat.cast 9 / 10 ^ 1) (Nat.cast 9 * (10 ^ 1)⁻¹) :))
   have q459 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q460 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q461 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q462 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q460 q461
   have q463 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q459 q462)
   have q464 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q463) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q465 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q464
   have q466 := HeckeWeil.Money.NormLemma.tr _ _ _ q465 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
   have q467 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q458 q466)
   have q468 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q130 _ q120 (@HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ _ (@HeckeWeil.Money.NormLemma.rr q15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q15 _)) q467
   have q469 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.9) _ _ _ q468 (HeckeWeil.Money.NormLemma.rr q142)
   have q470 := HeckeWeil.Money.Translate.yes _ _ q469 (@And.left _ _ (@R_bounds u))
   have q472 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q308 q310) (HeckeWeil.Money.weakenEq _ _ q58)
   have q477 := HeckeWeil.Money.payLeaf 1064755200 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497482997760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q477
   have q479 := HeckeWeil.Money.payRight _ _ _ q314 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q478)
   let q480 := HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 q177
   let q481 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q480 + q415)
   let q482 := q418 + (q481 + (HeckeWeil.Money.scale 452896774559221522315797653513667309363339264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q483 := HeckeWeil.Money.payLeft _ _ _ q482 _ (HeckeWeil.Money.payLeft _ _ _ q408 _ q479)
   let q484 := q302 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1064755200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q485 := q314 + q484 + q408 + q482
   have q486 := HeckeWeil.Money.payScale 326671072244100924924839623134497482229760000000000000000000000000000000000000000000000000000000000032667107224410092492483962313449748299776 10000 q485 (q409 + q482) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q483
   have q487 := HeckeWeil.Money.payLeft _ _ _ q408 _ (@HeckeWeil.Money.payLeft 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000226448387279610761157898826756833655214047232 q314 _ q484 _
     (@HeckeWeil.Money.payLeft 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000226448387279610761157898826756833655214047232 _ _ _ _
     (@HeckeWeil.Money.payLeaf 226448387279610761157898826756833655214047232 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000226448387279610761157898826756833655214047232 _)))
   let q488 := HeckeWeil.Money.scale 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000452896774559221522315797653513667310428094464 1 + HeckeWeil.Money.scale 221824 q15
   let q489 := q488 + q484 + q408
   have q490 := HeckeWeil.Money.payScale 326671072244100924924839623134497482229760000000000000000000000000000000000000000000000000000000000032667107224410092492483962313449748299776 6932 q485 (q489 + q482) 1
     (HeckeWeil.Money.payLeft _ _ _ q482 _ q487)
   have q491 := HeckeWeil.Money.payLt _ _ _ _ _ _ q486 q490 HeckeWeil.Money.LogConst.upper
   have q492 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1064755200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q253
   have q493 := HeckeWeil.Money.payRight _ _ _ q418 _ (HeckeWeil.Money.payRight _ _ _ q481 _ q492)
   have q494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q480 _ q420)
   have q495 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q494
   have q496 := HeckeWeil.Money.payRight _ _ _ q489 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q495)
   have q497 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q489 _ q493) q496 (@HeckeWeil.Money.DB.logPosLe _ q5 (@Real.exp_pos _) q86)
   have q498 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1064755200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeaf 221824 221824 q142)
   have q499 := HeckeWeil.Money.payLeft _ _ _ q408 _ (HeckeWeil.Money.payRight _ _ _ q488 _ q498)
   let q500 := q480 + q180
   let q501 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q500 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q502 := q418 + q501
   have q503 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000452896774559221522315797653513667310428094464 1) _
     (HeckeWeil.Money.payLeaf 221824 221824 q15)
   let q504 := q143 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1064755200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q505 := HeckeWeil.Money.payLeft _ _ _ q408 _ (HeckeWeil.Money.payLeft _ _ _ q504 _ q503)
   have q506 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q502 _ q499) (HeckeWeil.Money.payLeft _ _ _ q502 _ q505) (HeckeWeil.Money.DB.logPosLe _ _ q308 q310)
   have q507 := HeckeWeil.Money.stepTL _ _ _ q491 (HeckeWeil.Money.stepLL _ _ _ q497 q506)
   have q508 := HeckeWeil.Money.payLeft _ _ _ q501 _ (@HeckeWeil.Money.payLeft 221824 q165 _ q348 q163 (@HeckeWeil.Money.payRight 221824 _ q405 q159 q163 (@HeckeWeil.Money.payRight 221824 q164 q216 q162 q163
     (HeckeWeil.Money.payLeaf 221824 221824 q163))))
   let q509 := HeckeWeil.Money.scale 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000452896774559221522315797653513667310428094464 1 + HeckeWeil.Money.scale 443648 q15
   let q510 := q509 + q504
   let q511 := q510 + q408
   have q512 := HeckeWeil.Money.payRight _ _ _ q165 _ (@HeckeWeil.Money.payRight 221824 _ q174 q168 q172 (@HeckeWeil.Money.payRight 221824 q318 q173 q170 q172 (@HeckeWeil.Money.payLeaf 0 221824 q172)))
   have q513 := HeckeWeil.Money.payRight _ _ _ q511 _ (HeckeWeil.Money.payLeft _ _ _ q501 _ q512)
   have q515 := HeckeWeil.Money.payLeaf 0 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q516 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q500 _ q515)
   have q517 := HeckeWeil.Money.payRight _ _ _ q511 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q516)
   have q518 := HeckeWeil.Money.payRight _ _ _ q510 _ (@HeckeWeil.Money.payLeft 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 q403 _ q154 _
     (@HeckeWeil.Money.payLeft 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 _ _ q402 _
     (@HeckeWeil.Money.payLeaf 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971567725887733534257871688625016623266744244286 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971114829113174312735555890971502955957380905022 _)))
   have q519 := HeckeWeil.Money.payLeft _ _ _ (q176 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q500 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q518
   have q520 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q526 := fun (q521 : 0 < q16) (q522 : 0 ≤ q5) => have q525 := (fun (q523 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q523 q522) q521 :);
     (HeckeWeil.Money.refuteLe _ _ q525 :)
   have q527 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q5)
   have q536 := fun (q528 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q529 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q531 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q528 :);
     have q532 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q529 :); have q535 := (fun (q530 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q533 := (HeckeWeil.Money.stepTL _ _ _ q532
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q530) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q531 q533) :) :); (HeckeWeil.Money.refuteLe _ _ q535 :)
   have q537 := HeckeWeil.Money.protectCut _ q536 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q539 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q424)
   have q540 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q539
   have q541 := HeckeWeil.Money.payRight _ _ _ (q510 + (HeckeWeil.Money.scale 6533421444882018498496792462689949644595199999999999999999999999999999999999999999999999999999999942682555000907846993427579596519579224125149308
     (Real.log 1) + q402 + q154)) _ (HeckeWeil.Money.payRight _ _ _ q176 _ q540)
   have q542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6533421444882018498496792462689949644595199999999999999999999999999999999999999999999999999999999942682555000907846993427579596519579224125149308 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 226448387279610761157898826756833654681669632 _ _ q145 q146 (@HeckeWeil.Money.payLeaf 226448387279610761157898826756833655746424832 226448387279610761157898826756833654681669632 q146))
   have q543 := HeckeWeil.Money.payRight _ _ _ q510 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q542)
   let q544 := q176 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q181 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q548 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q6) _ (HeckeWeil.Money.payLeaf 0 1 q16)
   have q549 := HeckeWeil.Money.payRight _ _ _ q437 _ (@HeckeWeil.Money.payRight 1 _ _ q48 q6 (@HeckeWeil.Money.payLeaf 1 1 q6))
   have q554 := fun (q545 : q6 = q16) (q546 : q6 ≤ q15) => have q550 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q437 _ q548) q549 (HeckeWeil.Money.flipEq _ _ q545) :); have q553 := (fun (q547 : q15 < q16) =>
     have q551 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q6 q15 q549 (@HeckeWeil.Money.payLeft 1 q437 _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q546) (@HeckeWeil.Money.payLt 0 _ _ _ q15 q16
     (@HeckeWeil.Money.payLeft 1 q437 _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) (HeckeWeil.Money.payRight _ _ _ q437 _ q548) q547) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q550 q551) :) :);
     (HeckeWeil.Money.refuteLt _ _ q553 :)
   have q555 := HeckeWeil.Money.protectCut _ q554 (HeckeWeil.Money.DB.rpLog _ _ _ q50 q51) q59
   have q559 := HeckeWeil.Money.payLeaf 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654
     (Real.log 1)
   let q560 := q145 + HeckeWeil.Money.scale 452896774559221522315797653513667310428094464 q146
   have q561 := HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q560 _ q559)
   have q562 := HeckeWeil.Money.payLeft _ _ _ q544 _ (HeckeWeil.Money.payRight _ _ _ q510 _ q561)
   have q563 := HeckeWeil.Money.payLeaf 1064755200 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q564 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q563
   have q565 := HeckeWeil.Money.payRight _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q564)
   let q566 := HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log 1) + q560 + q154
   have q567 := HeckeWeil.Money.payLeft _ _ _ q544 _ (HeckeWeil.Money.payLeft _ _ _ q566 _ q565)
   let q568 := q509 + (q143 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789613127329854
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q566
   have q569 := HeckeWeil.Money.payScale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 1 (q510 + q566 + q544) (q568 + q544) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q567
   have q570 := HeckeWeil.Money.payLeaf 0 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q571 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q570)
   have q572 := HeckeWeil.Money.payRight _ _ _ q568 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q571)
   have q578 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q582 := fun (q573 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q574 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q576 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q573 :); have q577 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q574 :); have q581 := (fun (q575 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q579 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q578 q575 :); have q580 := (HeckeWeil.Money.stepTT _ _ _ q576 (HeckeWeil.Money.stepTL _ _ _ q577 q579) :);
     (HeckeWeil.Money.crash _ q580 :) :); (HeckeWeil.Money.refuteLe _ _ q581 :)
   have q583 := HeckeWeil.Money.protectCut _ q582 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q584 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q520 1) HeckeWeil.Money.DB.onePos q583
   have q585 := HeckeWeil.Money.payLt _ _ _ _ _ _ q562 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q569 q572) q584
   have q586 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789612062574654 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 226448387279610761157898826756833655214047232 q147 _ q145 q146 (@HeckeWeil.Money.payLeaf 226448387279610761157898826756833655214047232 226448387279610761157898826756833655214047232 q146))
   let q587 := q143 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497480525375550
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q588 := HeckeWeil.Money.scale 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000226448387279610761157898826756833655214047232 1 + HeckeWeil.Money.scale 443648 q15 + q587
   have q589 := HeckeWeil.Money.payRight _ _ _ q588 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q586)
   let q590 := q176 + (q182 + (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1064755200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 532377600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q591 := HeckeWeil.Money.payLeft _ _ _ q566 _ (@HeckeWeil.Money.payLeft 226448387279610761157898826756833655214047232 _ q509 q587 _ (@HeckeWeil.Money.payLeft 226448387279610761157898826756833655214047232 _ _ _ _
     (@HeckeWeil.Money.payLeaf 2264483872796107611578988267568336546816696320000000000000000000000000000000000000000000000000000000226448387279610761157898826756833655214047232 226448387279610761157898826756833655214047232 _)))
   have q592 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q590 _ q589) (HeckeWeil.Money.payLeft _ _ _ q590 _ q591)
   have q593 := HeckeWeil.Money.payLeaf 3266710722441009249248396231344974822297599999999999999999999999999999999999999999999999999999999971341277500453923496713789798259789613127329854 28985393571790177428211049824874707867398045696
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q594 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q593
   have q595 := HeckeWeil.Money.payRight _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q594)
   have q596 := HeckeWeil.Money.payLeft _ _ _ q590 _ (HeckeWeil.Money.payLeft _ _ _ q566 _ q595)
   let q597 := q568 + q590
   have q598 := HeckeWeil.Money.payScale 226448387279610761157898826756833655214047232 128 q597 (q509 + q587 + q566 + q590) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q596
   have q599 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q592 (HeckeWeil.Money.payNeg _ _ _ _ q598)
   have q600 := HeckeWeil.Money.payScale 665472 340282366920938463463374607431768211456 (q588 + q155 + q590) q597 (q146 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q599
   have q601 := HeckeWeil.Money.payLeft _ _ _ q155 _ (@HeckeWeil.Money.payLeft 665472 _ q187 q587 q15 (@HeckeWeil.Money.payRight 665472 _ _ _ q15 (@HeckeWeil.Money.payLeaf 443648 665472 q15)))
   have q606 := fun (q602 : 0 < q120) => have q605 := (fun (q603 : q15 ≤ 0) => have q604 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q15) q603 :); (HeckeWeil.Money.absurdLe _ _ q604 q602 :) :);
     (HeckeWeil.Money.refuteLe _ _ q605 :)
   let q610 := q187 + q587 + q155
   have q611 := HeckeWeil.Money.payRight _ _ _ q610 _ (@HeckeWeil.Money.payRight 532377600 q183 _ q176 _ (@HeckeWeil.Money.payRight 532377600 _ _ q182 _ (@HeckeWeil.Money.payRight 532377600 _ _ _ _ q266)))
   let q612 := q610 + q184
   have q613 := HeckeWeil.Money.payScale 129975 4096 q612 (q610 + q590) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q611
   have q614 := HeckeWeil.Money.payLeaf 3266710722441009249248396231344974822297600000000000000000000000000000000000000000000000000000000000326671072244100924924839623134497480525375550 2472384450 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q615 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 226448387279610761157898826756833654681669632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q614
   have q616 := HeckeWeil.Money.payRight _ _ _ q187 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q615)
   have q617 := HeckeWeil.Money.payLeft _ _ _ q184 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q616)
   have q618 := HeckeWeil.Money.payScale 129975 19022 q612 q188 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q617
   have q619 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q624 := fun (q139 : ¬q140 / Nat.cast (dF u) ≤ torRadiusV u (X u)) => have q341 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q340 q139) :); have q342 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.stepLT _ _ _ q328 q341) :); have q343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q317 q324 (HeckeWeil.Money.weakenEq _ _ q342) :); have q344 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q295 q305 q312) q343 :); have q345 := (HeckeWeil.Money.stepLL _ _ _ q282 (HeckeWeil.Money.stepLL _ _ _ q291 q344) :); have q346 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q215 q252) q345 :); have q368 := (HeckeWeil.Money.protectCut _ q366 (HeckeWeil.Money.stepLT _ _ _ q328 q341) q367 :); have q399 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q360 q368 q398) :); have q400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q349 _ q347) q354 (HeckeWeil.Money.weakenEq _ _ q399) :); have q411 := (HeckeWeil.Money.DB.evenPos _ 400
     (HeckeWeil.Money.protectCut _ q360 q368 q398) :); have q412 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q411 q311) :); have q413 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q404 q410
     (HeckeWeil.Money.weakenEq _ _ q412) :); have q471 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9) (HeckeWeil.Money.protectCut _ q360 q368 q398) :); have q473 := (HeckeWeil.Money.protectCut _ q457
     (HeckeWeil.Money.DB.rpLog _ _ _ q50 q51) q470 (HeckeWeil.Money.DB.logPosLe _ _ q308 q310) q471 q472 :); have q474 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q473) :); have q475 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q419 q423) q427 q474 :); have q476 := (HeckeWeil.Money.stepLL _ _ _ q400 (HeckeWeil.Money.stepLL _ _ _ q413 q475) :); have q514 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q511 _ q508) q513 (@HeckeWeil.Money.DB.logPosLt _ q171 (@HeckeWeil.Money.DB.Same.pos q160 _ (HeckeWeil.Money.DB.invSame q160) (HeckeWeil.Money.DB.mulPP _ _ q411 q311)) q341) :);
     have q538 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q520 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q526 q473 q527) q537 :); have q556 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right q16) _ _ _ (HeckeWeil.Money.Bridge.right q15) q473 q555 :); have q557 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q541 (HeckeWeil.Money.payLeft _ _ _ q544 _ q543) q556 :);
     have q558 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q517 q519 q538) q557 :); have q607 := (HeckeWeil.Money.protectCut _ q606 (HeckeWeil.Money.protectCut _ q360 q368 q398) :);
     have q608 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q15) 128 q607 :); have q609 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q600 (HeckeWeil.Money.payLeft _ _ _ q590 _ q601) q608 :);
     have q620 := (HeckeWeil.Money.stepLL _ _ _ q609 (HeckeWeil.Money.payLe _ _ _ _ _ _ q613 q618 q619) :); have q621 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q514 q558) (HeckeWeil.Money.stepTL _ _ _ q585 q620) :);
     have q622 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q476 q507) q621 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q346 q622) :)
   have q631 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q635 := fun (q626 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q627 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q629 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q626 :); have q630 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q627 :); have q634 := (fun (q628 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q632 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q631 q628 :); have q633 := (HeckeWeil.Money.stepTT _ _ _ q629 (HeckeWeil.Money.stepTT _ _ _ q630 q632) :);
     (HeckeWeil.Money.crash _ q633 :) :); (HeckeWeil.Money.refuteLt _ _ q634 :)
   have q636 := HeckeWeil.Money.protectCut _ q635 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q637 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q520 2) HeckeWeil.Money.DB.onePos q636
   have q638 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q16) _ _ _ (HeckeWeil.Money.Bridge.right q15) (HeckeWeil.Money.DB.mulPP _ _ q637 q87) q555
   have q639 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q15) q638
   let q641 := q120 ^ 5
   have q645 := fun (q640 : q641 ≤ 0) => have q644 := (fun (q642 : 0 < q120) => have q643 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q120 2) q642 :); (HeckeWeil.Money.absurdLt _ _ q643 q640 :) :);
     (HeckeWeil.Money.refuteLt _ _ q644 :)
   let q647 := q641 * s
   have q652 := fun (q646 : q647 ≤ 0) (q648 : 0 < s) => have q651 := (fun (q649 : 0 < q641) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q649 q648) q646 :); (HeckeWeil.Money.refuteLt _ _ q651 :)
   let q669 := q120 ^ 3500
   let q670 := q669 * q647
   let q671 := HeckeWeil.Money.NormLemma.qp 9 0 * q122
   let q676 := Real.log q641
   let q678 := Real.log q669
   have q682 := HeckeWeil.Money.payLeaf 102400000 71680000000 q150
   let q683 := HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 20480000 q678
   let q684 := HeckeWeil.Money.scale 20480000 q676
   let q685 := Real.log q647
   let q686 := HeckeWeil.Money.scale 20480000 q685
   let q687 := q686 + HeckeWeil.Money.scale 20480000 (Real.log s)
   let q688 := q684 + q687
   have q689 := HeckeWeil.Money.payLeft _ _ _ q688 _ (HeckeWeil.Money.payLeft _ _ _ q683 _ q682)
   let q690 := HeckeWeil.Money.scale 30822400000 q146
   let q691 := HeckeWeil.Money.scale 61644800000 (Real.log 1) + q690
   let q692 := HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991736047320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q691
   let q693 := HeckeWeil.Money.scale 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q692
   let q694 := Real.log q670
   let q695 := HeckeWeil.Money.scale 20480000 q694
   let q696 := HeckeWeil.Money.scale 20480000 q169
   let q697 := q695 + q696
   let q698 := Real.log q122
   let q699 := HeckeWeil.Money.scale 20480000 q698
   let q700 := Real.log q671
   let q701 := HeckeWeil.Money.scale 20480000 q700
   let q702 := q699 + (q701 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)))
   let q703 := q697 + q702
   let q704 := HeckeWeil.Money.scale 30822400000 q177
   let q705 := HeckeWeil.Money.scale 30822400000 q179
   let q706 := q704 + q705
   let q707 := HeckeWeil.Money.scale 30822400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q706
   let q708 := q707 + (HeckeWeil.Money.scale 30822400000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61644800000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q709 := q703 + q708
   have q710 := HeckeWeil.Money.payLeft _ _ _ q709 _ (HeckeWeil.Money.payRight _ _ _ q693 _ q689)
   let q711 := HeckeWeil.Money.scale 102400000 q150
   let q712 := HeckeWeil.Money.scale 71782400000 q150
   let q713 := q712 + q683 + q688
   let q714 := q693 + q713
   have q715 := HeckeWeil.Money.payScale 20480000 3500 (q693 + (q711 + q683 + q688) + q709) (q714 + q709) q150 q710
   have q716 := HeckeWeil.Money.payLeft _ _ _ q688 _ (@HeckeWeil.Money.payRight 20480000 q683 _ q711 q678 (@HeckeWeil.Money.payRight 20480000 _ _ _ q678 (@HeckeWeil.Money.payLeaf 20480000 20480000 q678)))
   have q717 := HeckeWeil.Money.payLeft _ _ _ q709 _ (HeckeWeil.Money.payRight _ _ _ q693 _ q716)
   let q719 := HeckeWeil.Money.scale 40960000 q678
   let q720 := HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q719
   have q721 := HeckeWeil.Money.payLeft _ _ _ q720 _ (HeckeWeil.Money.payLeaf 0 102400000 q150)
   have q722 := HeckeWeil.Money.payRight _ _ _ q693 _ (HeckeWeil.Money.payLeft _ _ _ q688 _ q721)
   let q723 := HeckeWeil.Money.scale 0 q150 + q720
   have q724 := HeckeWeil.Money.payScale 20480000 5 (q693 + (q723 + q688) + q709) (q693 + (q711 + q720 + q688) + q709) q150 (HeckeWeil.Money.payLeft _ _ _ q709 _ q722)
   have q725 := HeckeWeil.Money.payRight _ _ _ q693 _ (@HeckeWeil.Money.payRight 20480000 q688 _ q723 q676 (@HeckeWeil.Money.payLeft 20480000 q684 _ q687 q676 (@HeckeWeil.Money.payLeaf 20480000 20480000 q676)))
   have q727 := HeckeWeil.Money.payLeft _ _ _ q708 _ (@HeckeWeil.Money.payLeft 20480000 _ q697 q702 q169 (@HeckeWeil.Money.payRight 20480000 q228 q696 q695 q169 (@HeckeWeil.Money.payLeaf 0 20480000 q169)))
   let q728 := HeckeWeil.Money.scale 40960000 q676
   let q729 := q728 + q687
   let q730 := q693 + (q723 + q729)
   have q731 := HeckeWeil.Money.payRight _ _ _ q693 _ (@HeckeWeil.Money.payLeft 40960000000 q723 _ q729 q150 (@HeckeWeil.Money.payLeft 40960000000 _ _ q720 q150 (@HeckeWeil.Money.payLeaf 0 40960000000 q150)))
   let q732 := q695 + q228
   let q733 := q732 + q702
   let q734 := q733 + q708
   let q735 := HeckeWeil.Money.scale 40960000000 q150
   let q736 := q735 + q720 + q729
   let q737 := q693 + q736 + q734
   have q738 := HeckeWeil.Money.payScale 20480000 2000 (q730 + q734) q737 q150 (HeckeWeil.Money.payLeft _ _ _ q734 _ q731)
   have q740 := HeckeWeil.Money.payLeaf 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 308224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q741 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30822400000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q740
   have q742 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q692 _ q741)
   let q743 := HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q692 + q736
   let q744 := q743 + q734
   have q745 := HeckeWeil.Money.payScale 30822400000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q744 q737 1 (HeckeWeil.Money.payLeft _ _ _ q734 _ q742)
   have q746 := HeckeWeil.Money.payLeaf 30822400000 30822400000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q747 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1) _ q746
   have q748 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q692 _ q747)
   have q749 := HeckeWeil.Money.payScale 30822400000 1 q744 (HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 61644800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q692 + q736 + q734)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q734 _ q748)
   have q751 := HeckeWeil.Money.payLeaf 30822400000 30822400000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q752 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q751
   have q753 := HeckeWeil.Money.payRight _ _ _ q733 _ (HeckeWeil.Money.payRight _ _ _ q707 _ q752)
   have q757 := HeckeWeil.Money.payLeaf 61644800000 61644800000 (Real.log 1)
   have q758 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991736047320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q690 _ q757)
   have q759 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q758
   let q760 := q707 + (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61644800000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q761 := HeckeWeil.Money.payLeft _ _ _ (q733 + q760) _ (HeckeWeil.Money.payLeft _ _ _ q736 _ q759)
   have q763 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
   have q764 := HeckeWeil.Money.payRight _ _ _ q699 _ (HeckeWeil.Money.payRight _ _ _ q701 _ q763)
   have q765 := HeckeWeil.Money.payLeft _ _ _ q760 _ (HeckeWeil.Money.payRight _ _ _ q732 _ q764)
   let q766 := HeckeWeil.Money.scale 123289600000 (Real.log 1) + q690
   let q767 := HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991736047320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q766) + q736
   have q768 := HeckeWeil.Money.payLeaf 61644800000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q769 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q768
   have q770 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q769
   let q771 := q732 + (q699 + (q701 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))))
   have q772 := HeckeWeil.Money.payRight _ _ _ q771 _ (HeckeWeil.Money.payRight _ _ _ q707 _ q770)
   let q773 := q771 + (q707 + (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61665280000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q774 := HeckeWeil.Money.payScale 20480000 1 (q767 + (q771 + q760)) (q767 + q773) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q767 _ q772)
   have q775 := HeckeWeil.Money.payLeaf 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991736047320000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q776 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q766 _ q775)
   have q777 := HeckeWeil.Money.payLeft _ _ _ q773 _ (HeckeWeil.Money.payLeft _ _ _ q736 _ q776)
   have q779 := HeckeWeil.Money.payLeaf 20480000 61644800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q780 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q779
   have q781 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q780
   have q782 := HeckeWeil.Money.payRight _ _ _ q771 _ (HeckeWeil.Money.payRight _ _ _ q707 _ q781)
   let q783 := HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991736067800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q766)
   let q784 := q783 + q736
   let q785 := q771 + (q707 + (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q786 := HeckeWeil.Money.payScale 30822400000 2 (q784 + q785) (q784 + (q771 + (q707 + (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61665280000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q784 _ q782)
   have q787 := HeckeWeil.Money.payLeaf 0 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q788 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61665280000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q787
   have q789 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q788
   have q790 := HeckeWeil.Money.payRight _ _ _ q771 _ (HeckeWeil.Money.payRight _ _ _ q707 _ q789)
   have q791 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q786 (HeckeWeil.Money.payRight _ _ _ q784 _ q790)
   have q792 := HeckeWeil.Money.payLeft _ _ _ q729 _ (@HeckeWeil.Money.payRight 30822400000 q720 _ q735 _ (@HeckeWeil.Money.payLeft 30822400000 _ _ q719 _ (@HeckeWeil.Money.payLeaf 30822400000 30822400000 _)))
   have q793 := HeckeWeil.Money.payLeft _ _ _ q785 _ (HeckeWeil.Money.payRight _ _ _ q783 _ q792)
   have q796 := HeckeWeil.Money.payLeaf 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674423000000 61644800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q797 := HeckeWeil.Money.scale 92467200000 (Real.log 1) + q690
   have q798 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q797 _ q796)
   let q799 := q735 + (HeckeWeil.Money.scale 61644800000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q719)
   let q800 := q799 + q729
   have q801 := HeckeWeil.Money.payLeft _ _ _ q785 _ (HeckeWeil.Money.payLeft _ _ _ q800 _ q798)
   let q802 := HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674423000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q797)
   let q803 := q802 + q800
   have q804 := HeckeWeil.Money.payScale 30822400000 2 (q803 + q785)
     (HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991736067800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q797) + q800 + q785) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q801
   have q805 := HeckeWeil.Money.payLeaf 92467200000 30822400000 (Real.log 1)
   have q806 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991736067800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q690 _ q805)
   have q807 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q806
   have q808 := HeckeWeil.Money.payLeft _ _ _ q785 _ (HeckeWeil.Money.payLeft _ _ _ q800 _ q807)
   have q809 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q787
   have q810 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q809
   have q811 := HeckeWeil.Money.payRight _ _ _ q771 _ (HeckeWeil.Money.payRight _ _ _ q707 _ q810)
   have q813 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q700)
   have q814 := HeckeWeil.Money.payRight _ _ _ q732 _ (HeckeWeil.Money.payRight _ _ _ q699 _ q813)
   let q815 := q707 + (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q816 := HeckeWeil.Money.payRight _ _ _ q803 _ (HeckeWeil.Money.payLeft _ _ _ q815 _ q814)
   let q817 := HeckeWeil.Money.scale 0 q700
   have q818 := HeckeWeil.Money.payRight _ _ _ q699 _ (HeckeWeil.Money.payRight _ _ _ q817 _ q763)
   have q819 := HeckeWeil.Money.payLeft _ _ _ q815 _ (HeckeWeil.Money.payRight _ _ _ q732 _ q818)
   let q820 := q817 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
   have q821 := HeckeWeil.Money.payLeft 20480000 q699 (HeckeWeil.Money.scale 40960000 q698) q820 q698 (HeckeWeil.Money.payLeaf 20480000 20480000 q698)
   have q822 := HeckeWeil.Money.payLeft _ _ _ q815 _ (HeckeWeil.Money.payRight _ _ _ q732 _ q821)
   have q823 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q803 _ q819) (HeckeWeil.Money.payRight _ _ _ q803 _ q822)
   have q826 := HeckeWeil.Money.payRight _ _ _ q695 _ (HeckeWeil.Money.payLeaf 0 20480000 q169)
   let q827 := q699 + q820
   have q828 := HeckeWeil.Money.payLeft _ _ _ q815 _ (HeckeWeil.Money.payLeft _ _ _ q827 _ q826)
   have q829 := HeckeWeil.Money.payRight _ _ _ q799 _ (@HeckeWeil.Money.payRight 20480000 q687 _ q728 _ (@HeckeWeil.Money.payRight 20480000 _ _ q686 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
   let q830 := q697 + q827 + q815
   have q831 := HeckeWeil.Money.payLeft _ _ _ q830 _ (HeckeWeil.Money.payRight _ _ _ q802 _ q829)
   have q832 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q803 _ q828) q831
   have q837 := fun (q833 : 0 < q671) => have q836 := (fun (q834 : q122 ≤ 0) => have q835 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 9 0 q122) q834 :); (HeckeWeil.Money.absurdLe _ _ q835 q833 :) :);
     (HeckeWeil.Money.refuteLe _ _ q836 :)
   let q842 := q728 + (q686 + HeckeWeil.Money.scale 40960000 (Real.log s))
   have q843 := HeckeWeil.Money.payLeft _ _ _ q842 _ (@HeckeWeil.Money.payRight 30822400000 q720 _ q735 _ (@HeckeWeil.Money.payLeft 30822400000 _ _ q719 _ (@HeckeWeil.Money.payLeaf 30822400000 30822400000 _)))
   let q844 := HeckeWeil.Money.scale 92467200000 (Real.log 1) + HeckeWeil.Money.scale 0 q146
   let q845 := HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674423000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q844
   let q846 := HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q845
   have q847 := HeckeWeil.Money.payLeft _ _ _ q830 _ (HeckeWeil.Money.payRight _ _ _ q846 _ q843)
   have q848 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 92467200000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 30822400000 q146)
   have q849 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674423000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q848
   have q850 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q849
   have q851 := HeckeWeil.Money.payLeft _ _ _ (q799 + q842) _ q850
   have q852 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q847 (HeckeWeil.Money.payLeft _ _ _ q830 _ q851)
   have q853 := HeckeWeil.Money.payRight _ _ _ q846 _ (@HeckeWeil.Money.payLeft 30822400000 _ _ q842 q150 (@HeckeWeil.Money.payLeft 30822400000 q735 q712 q720 q150 (@HeckeWeil.Money.payLeaf 40960000000 30822400000 q150)))
   have q859 := fun (q854 : 0 < q122) (q855 : 0 ≤ s) => have q858 := (fun (q856 : q121 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q856 q855) q854 :); (HeckeWeil.Money.refuteLe _ _ q858 :)
   have q865 := fun (q861 : 0 ≤ q641) => have q864 := (fun (q862 : q120 < 0) => have q863 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.oddSame q120 2) q862 :); (HeckeWeil.Money.absurdLt _ _ q863 q861 :) :);
     (HeckeWeil.Money.refuteLt _ _ q864 :)
   have q871 := fun (q866 : 0 ≤ q647) (q867 : 0 < s) => have q870 := (fun (q868 : q641 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q868 q867) q866 :); (HeckeWeil.Money.refuteLt _ _ q870 :)
   have q875 := HeckeWeil.Money.payLeft _ _ _ q687 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q676)
   let q876 := q712 + q720
   have q877 := HeckeWeil.Money.payRight _ _ _ q846 _ (HeckeWeil.Money.payRight _ _ _ q876 _ q875)
   have q878 := HeckeWeil.Money.payRight _ _ _ q876 _ (@HeckeWeil.Money.payRight 20480000 q687 _ q728 _ (@HeckeWeil.Money.payRight 20480000 _ _ q686 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
   have q879 := HeckeWeil.Money.payLeft _ _ _ q830 _ (HeckeWeil.Money.payRight _ _ _ q846 _ q878)
   have q880 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q830 _ q877) q879
   have q881 := HeckeWeil.Money.payLeft 20480000 q686 (HeckeWeil.Money.scale 40960000 q685) (HeckeWeil.Money.scale 20480000 (Real.log s)) q685 (HeckeWeil.Money.payLeaf 20480000 20480000 q685)
   have q882 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payRight _ _ _ q684 _ q881)
   have q883 := HeckeWeil.Money.payLeft _ _ _ q830 _ (HeckeWeil.Money.payRight _ _ _ q846 _ q882)
   have q887 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q678)
   have q888 := HeckeWeil.Money.payLeft _ _ _ q688 _ (HeckeWeil.Money.payRight _ _ _ q712 _ q887)
   have q889 := HeckeWeil.Money.payLeft _ _ _ q830 _ (HeckeWeil.Money.payRight _ _ _ q846 _ q888)
   have q890 := HeckeWeil.Money.payLeft _ _ _ q815 _ (@HeckeWeil.Money.payLeft 20480000 q697 _ q827 q694 (@HeckeWeil.Money.payLeft 20480000 q695 _ q696 q694 (@HeckeWeil.Money.payLeaf 20480000 20480000 q694)))
   let q891 := q846 + q713
   have q896 := HeckeWeil.Money.payLeaf 0 30822400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q897 := HeckeWeil.Money.payLeft _ _ _ (q704 + q415) _ q896
   have q898 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q897
   let q899 := HeckeWeil.Money.scale 40960000 q694 + q696 + q827
   have q900 := HeckeWeil.Money.payRight _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q899 _ q898)
   have q901 := HeckeWeil.Money.payRight _ _ _ q704 _ (HeckeWeil.Money.payLeaf 0 30822400000 q179)
   have q902 := HeckeWeil.Money.payRight 30822400000 (q704 + q415) q706 (HeckeWeil.Money.scale 30822400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q179 q901
   have q903 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q902
   have q904 := HeckeWeil.Money.payRight _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q899 _ q903)
   have q905 := HeckeWeil.Money.payLeaf 30822400000 30822400000 q177
   have q906 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q415 _ q905)
   have q907 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q906
   have q908 := HeckeWeil.Money.payRight _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q899 _ q907)
   have q912 := HeckeWeil.Money.payLeaf 0 2136300544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1
   have q913 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30822400000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q912
   have q914 := HeckeWeil.Money.payLeft _ _ _ q713 _ (HeckeWeil.Money.payLeft _ _ _ q845 _ q913)
   let q915 := HeckeWeil.Money.scale 61644800000 q177
   let q916 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q915 + q415)
   let q917 := q899 + (q916 + (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q918 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 30822400000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q845 + q713 + q917
   have q919 := HeckeWeil.Money.payScale 308224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099167438204 6931 q918 (q891 + q917) 1 (HeckeWeil.Money.payLeft _ _ _ q917 _ q914)
   have q920 := HeckeWeil.Money.payLeaf 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674423000000 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674382040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q921 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q844 _ q920)
   have q922 := HeckeWeil.Money.payLeft _ _ _ q917 _ (HeckeWeil.Money.payLeft _ _ _ q713 _ q921)
   let q923 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6164480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001983348805040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q844) + q713 + q917
   have q924 := HeckeWeil.Money.payScale 308224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099167438204 10000 q918 q923 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q922
   have q927 := HeckeWeil.Money.payLeaf 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991817480470000 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991531324570000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q928 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q844 _ q927)
   have q929 := HeckeWeil.Money.payLeft _ _ _ q917 _ (HeckeWeil.Money.payLeft _ _ _ q713 _ q928)
   let q930 := HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991817480470000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q844
   let q931 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 30822400000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q930 + q713 + q917
   have q932 := HeckeWeil.Money.payScale 308224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099153132457 10000 q931 q923 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q929
   have q933 := HeckeWeil.Money.payLeaf 0 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1
   have q934 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30822400000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q933
   have q935 := HeckeWeil.Money.payLeft _ _ _ q713 _ (HeckeWeil.Money.payLeft _ _ _ q930 _ q934)
   let q936 := HeckeWeil.Money.scale 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q930 + q713 + q917
   have q937 := HeckeWeil.Money.payScale 308224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099153132457 6932 q931 q936 1 (HeckeWeil.Money.payLeft _ _ _ q917 _ q935)
   have q938 := HeckeWeil.Money.payLeaf 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674402520000 143077950000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q939 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q844 _ q938)
   have q940 := HeckeWeil.Money.payLeft _ _ _ q917 _ (HeckeWeil.Money.payLeft _ _ _ q713 _ q939)
   let q941 := HeckeWeil.Money.scale 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674402520000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q844) + q713
   let q942 := q941 + q917
   have q943 := HeckeWeil.Money.payScale 15045000 9510 q942 q936 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q940
   have q944 := HeckeWeil.Money.payLeaf 20480000 61624320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q945 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q944
   have q946 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q945
   have q947 := HeckeWeil.Money.payRight _ _ _ q899 _ (HeckeWeil.Money.payRight _ _ _ q916 _ q946)
   have q948 := HeckeWeil.Money.payScale 15045000 4096 q942 (q941 + (q899 + (q916 + (HeckeWeil.Money.scale 61644800000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61644800000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q941 _ q947)
   have q949 := HeckeWeil.Money.payRight _ _ _ q915 _ (HeckeWeil.Money.payLeaf 0 30822400000 q179)
   have q950 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q949
   have q951 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30822400000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61644800000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q950
   have q952 := HeckeWeil.Money.payRight _ _ _ q941 _ (HeckeWeil.Money.payRight _ _ _ q899 _ q951)
   let q956 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q915 + q705) + (HeckeWeil.Money.scale 30822400000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61644800000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q957 := HeckeWeil.Money.payLeft _ _ _ q956 _ (@HeckeWeil.Money.payLeft 20480000 q697 _ q827 q694 (@HeckeWeil.Money.payLeft 20480000 q695 _ q696 q694 (@HeckeWeil.Money.payLeaf 20480000 20480000 q694)))
   have q958 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q700)
   have q959 := HeckeWeil.Money.payRight 20480000 q820 (q701 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) q699 q700 q958
   have q960 := HeckeWeil.Money.payLeft _ _ _ q956 _ (HeckeWeil.Money.payRight _ _ _ q697 _ q959)
   have q962 := HeckeWeil.Money.payRight 30822400000 q706 (q915 + q705) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q177 (HeckeWeil.Money.payLeft _ _ _ q705 _ q905)
   have q963 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30822400000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61644800000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q962
   have q964 := HeckeWeil.Money.payRight _ _ _ q941 _ (HeckeWeil.Money.payRight _ _ _ q703 _ q963)
   have q965 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674402520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q848
   have q966 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q965
   let q967 := q703 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q706 + (HeckeWeil.Money.scale 30822400000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 61644800000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 30822400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q968 := HeckeWeil.Money.payLeft _ _ _ q967 _ (HeckeWeil.Money.payLeft _ _ _ q713 _ q966)
   have q970 := HeckeWeil.Money.payLeaf 61644800000 30822400000 (Real.log 1)
   have q971 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674402520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q690 _ q970)
   have q972 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q971
   have q973 := HeckeWeil.Money.payLeft _ _ _ q967 _ (HeckeWeil.Money.payLeft _ _ _ q713 _ q972)
   have q974 := HeckeWeil.Money.payLeaf 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674402520000 61644800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q975 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q691 _ q974)
   have q976 := HeckeWeil.Money.payLeft _ _ _ q967 _ (HeckeWeil.Money.payLeft _ _ _ q713 _ q975)
   have q977 := HeckeWeil.Money.payScale 30822400000 2 (HeckeWeil.Money.scale 2136608768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687329514191924 1 + HeckeWeil.Money.scale 30822400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3082240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991674402520000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q691) + q713 + q967) (q714 + q967) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q976
   have q978 := HeckeWeil.Money.payRight _ _ _ q714 _ (@HeckeWeil.Money.payRight 30822400000 _ q708 q703 _ (@HeckeWeil.Money.payLeft 30822400000 _ q707 _ _ (@HeckeWeil.Money.payLeft 30822400000 _ _ q706 _ q896)))
   have q984 := fun (q653 : q370 = q371 → q6 = q16 → 0 < q120 → q15 ≤ q6 → 0 < q16) (q654 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q655 : q16 ≤ q15) (q656 : q15 ≤ q6) (q657 : q6 = q16) (q658 : 0 ≤ s) (q659 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q179) (q660 : HeckeWeil.Money.scale 9510 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q661 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q662 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q663 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q664 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q665 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q666 : Real.log 1 = 0) (q667 : 0 < s)
     (q668 : q670 < q671) (q672 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q673 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q674 : q169 = HeckeWeil.Money.scale 2000 q150) (q675 : q676 = HeckeWeil.Money.scale 5 q150) (q677 : q678 = HeckeWeil.Money.scale 3500 q150) (q679 : 0 ≤ q669) (q680 : q370 = q371) =>
     have q718 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q715 q717 (@HeckeWeil.Money.flipEq q678 _ q677) :); have q726 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q724 (HeckeWeil.Money.payLeft _ _ _ q709 _ q725)
     (@HeckeWeil.Money.flipEq q676 _ q675) :); have q739 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q730 _ q727) q738 (@HeckeWeil.Money.weakenEq q169 _ q674) :);
     have q750 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q745 q749 (@HeckeWeil.Money.flipEq _ _ q673) :); have q754 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q734 _ q748) (HeckeWeil.Money.payRight _ _ _ q743 _ q753)
     (@HeckeWeil.Money.flipEq _ _ q672) :); have q755 := (HeckeWeil.Money.stepLL _ _ _ q739 (HeckeWeil.Money.stepLL _ _ _ q750 q754) :); have q756 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q718 q726) q755 :);
     have q762 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 61644800000 _) q761 (HeckeWeil.Money.flipEq _ _ q666) :); have q778 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q767 _ q765)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q774 q777) (@HeckeWeil.Money.weakenEq _ _ q663) :); have q794 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q791 q793 (@HeckeWeil.Money.flipEq _ _ q662) :); have q795 := (HeckeWeil.Money.stepLL _ _ _ q762
     (HeckeWeil.Money.stepLL _ _ _ q778 q794) :); have q812 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q804 q808) (HeckeWeil.Money.payRight _ _ _ q803 _ q811) (@HeckeWeil.Money.flipEq _ _ q661) :);
     have q953 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 30822400000 _ _ q941 _ (@HeckeWeil.Money.payRight 30822400000 _ _ q899 _ (@HeckeWeil.Money.payRight 30822400000 _ _ q916 _ q752))) q952 q659 :);
     have q954 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q943 q948 q660) q953 :); have q955 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q932 q937 q664) q954 :);
     have q979 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q973 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q977 q978) q654 :); have q983 := (fun (q681 : 0 ≤ q647) => have q824 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.DB.mulNN _ _ q679 q681) q668 :); have q825 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q824) :); have q838 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q837 q824) :);
     have q839 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q803 _ q822) q832 (HeckeWeil.Money.weakenEq _ _ q838) :); have q840 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q816 q823 q825) q839 :); have q841 := (HeckeWeil.Money.stepLL _ _ _ q795 (HeckeWeil.Money.stepLL _ _ _ q812 q840) :); have q860 := (HeckeWeil.Money.protectCut _ q859
     (HeckeWeil.Money.protectCut _ q837 q824) q658 :); have q872 := (HeckeWeil.Money.protectCut _ q865 (HeckeWeil.Money.protectCut _ q871 q681 q667) :); have q873 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q360 q860 q872) :); have q874 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q852 (HeckeWeil.Money.payLeft _ _ _ q830 _ q853) (HeckeWeil.Money.flipEq _ _ q873) :); have q884 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.oddSame q120 2) (HeckeWeil.Money.protectCut _ q360 q860 q872) :); have q885 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q884 q667) :); have q886 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q880 q883
     (HeckeWeil.Money.flipEq _ _ q885) :); have q892 := (HeckeWeil.Money.DB.evenPos _ 3500 (HeckeWeil.Money.protectCut _ q360 q860 q872) :); have q893 := (HeckeWeil.Money.DB.mulPP _ _ q892 (HeckeWeil.Money.DB.mulPP _ _ q884 q667) :);
     have q894 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q893) :); have q895 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q889 q883) (HeckeWeil.Money.payRight _ _ _ q891 _ q890) q894 :);
     have q909 := (q653 q680 q657 (HeckeWeil.Money.protectCut _ q360 q860 q872) q656 :); have q910 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q909) :); have q911 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q900 q904) q908 q910 :); have q925 := (HeckeWeil.Money.stepLT _ _ _ q911 (HeckeWeil.Money.payLt _ _ _ _ _ _ q919 q924 q665) :); have q926 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q874 q886) (HeckeWeil.Money.stepLT _ _ _ q895 q925) :); have q961 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q941 _ q957) (HeckeWeil.Money.payRight _ _ _ q941 _ q960)
     (HeckeWeil.Money.DB.logPosLt _ _ q893 q668) :); have q969 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q964 q968 (@HeckeWeil.Money.Bridge.cmpLe _ q16 q177 (HeckeWeil.Money.Bridge.right q16) _ q15 q146
     (HeckeWeil.Money.Bridge.right q15) q909 q655) :); have q980 := (HeckeWeil.Money.stepTL _ _ _ q961 (HeckeWeil.Money.stepLL _ _ _ q969 q979) :); have q981 := (HeckeWeil.Money.stepTT _ _ _ q926 (HeckeWeil.Money.stepTT _ _ _ q955 q980) :);
     have q982 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q756 q841) q981 :); (HeckeWeil.Money.crash _ q982 :) :); (HeckeWeil.Money.refuteLe _ _ q983 :)
   let q990 := HeckeWeil.Money.scale 0 q120
   let q991 := HeckeWeil.Money.scale 100 q16
   let q992 := q991 + HeckeWeil.Money.scale 100 q6
   let q993 := q371 + q990 + q992
   have q994 := HeckeWeil.Money.payScale 1 1 q993 (q378 + q992) q120 (@HeckeWeil.Money.payLeft 1 _ q378 _ q120 (@HeckeWeil.Money.payRight 1 _ q370 q371 q120 (@HeckeWeil.Money.payLeaf 0 1 q120)))
   let q995 := HeckeWeil.Money.scale 200 q15 + q990
   have q996 := HeckeWeil.Money.payScale 1 100 q993 (q995 + q992) q15 (@HeckeWeil.Money.payLeft 100 _ _ q992 q15 (@HeckeWeil.Money.payLeft 100 q371 _ q990 q15 (@HeckeWeil.Money.payLeaf 100 100 q15)))
   have q998 := HeckeWeil.Money.payRight _ _ _ q991 _ (HeckeWeil.Money.payLeaf 0 100 q6)
   have q999 := HeckeWeil.Money.payLeft _ _ _ q441 _ (HeckeWeil.Money.payLeaf 100 100 q16)
   let q1001 := HeckeWeil.Money.scale 200 q16 + q441
   have q1002 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q15) _ (HeckeWeil.Money.payLeaf 0 1 q120)
   have q1008 := fun (q985 : q370 = q371) (q986 : q6 = q16) (q987 : 0 < q120) (q988 : q15 ≤ q6) => have q997 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q994 q996 (HeckeWeil.Money.weakenEq _ _ q985) :);
     have q1000 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q995 _ q998) (HeckeWeil.Money.payRight _ _ _ q995 _ q999) (HeckeWeil.Money.weakenEq _ _ q986) :); have q1003 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payZero 1 (q995 + q1001)) (HeckeWeil.Money.payLeft _ _ _ q1001 _ q1002) q987 :); have q1004 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 q378 _ _ q15 (@HeckeWeil.Money.payLeft 100 q371 _ q370 q15
     (@HeckeWeil.Money.payLeaf 100 100 q15))) (@HeckeWeil.Money.payRight 100 _ q992 q378 q6 q998) q988 :); have q1007 := (fun (q989 : q16 ≤ 0) => have q1005 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q16 _
     (@HeckeWeil.Money.payRight 100 _ q1001 _ q16 q999) (@HeckeWeil.Money.payZero 100 _) q989) q1004 :); have q1006 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q997 q1000) (HeckeWeil.Money.stepTL _ _ _ q1003 q1005) :);
     (HeckeWeil.Money.crash _ q1006 :) :); (HeckeWeil.Money.refuteLe _ _ q1007 :)
   have q1009 := HeckeWeil.Money.DB.logPosLe _ _ q60 (HeckeWeil.Money.weakenEq _ _ q58)
   have q1010 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
   have q1011 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q133
   have q1012 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q130 _ q120 (@HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ _ (@HeckeWeil.Money.NormLemma.rr q15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q15 _)) (HeckeWeil.Money.NormLemma.qp_nat 4)
   have q1013 := HeckeWeil.Money.NormLemma.tr _ _ _ q1012 (HeckeWeil.Money.NormLemma.rpnat q120 4)
   have q1014 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q130 (Nat.cast (OfNat.ofNat (nat_lit 5)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5) q1013
   have q1015 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q1014
   have q1016 := HeckeWeil.Money.NormLemma.tr _ _ _ q1015 (HeckeWeil.Money.NormLemma.ticomm s q641)
   have q1017 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q130 _ q120 (@HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ _ (@HeckeWeil.Money.NormLemma.rr q15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q15 _)) (HeckeWeil.Money.NormLemma.qp_nat 3499)
   have q1018 := HeckeWeil.Money.NormLemma.tr _ _ _ q1017 (HeckeWeil.Money.NormLemma.rpnat q120 3499)
   have q1019 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q130 (Nat.cast (OfNat.ofNat (nat_lit 3500)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3500) q1018
   have q1020 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1016 q1019
   have q1021 := HeckeWeil.Money.NormLemma.tr _ _ _ q1020 (HeckeWeil.Money.NormLemma.ticomm q647 q669)
   have q1022 := HeckeWeil.Money.Translate.r_le (10 * widthV u s) _ _ _ q1011 q1021
   have q1024 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1028 := fun (q625 : (¬10 * widthV u s ≤ s * L u ^ 5 * L u ^ 3500 :)) => have q1023 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1022 q625) :); have q1025 := (HeckeWeil.Money.protectCut _ q984
     (HeckeWeil.Money.protectCut _ q1008) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q520 2) HeckeWeil.Money.DB.onePos q636) q555 q1009
     (HeckeWeil.Money.DB.rpLog _ _ _ q50 q51) (HeckeWeil.Money.relax _ _ hs) (@HeckeWeil.Money.DB.logPosLe _ q5 (@Real.exp_pos _) q86) q1010 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl)
     (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one hs q1023 (@Real.log_exp _) q1024 (HeckeWeil.Money.DB.powLog q120 2000) (HeckeWeil.Money.DB.powLog q120 5)
     (HeckeWeil.Money.DB.powLog q120 3500) (HeckeWeil.Money.DB.evenNN q120 1750) (HeckeWeil.Money.DB.mulScale 99 0 q15) :); have q1026 := (HeckeWeil.Money.protectCut _ q652 (HeckeWeil.Money.relax _ _ q1025) hs :);
     (HeckeWeil.Money.badPair _ _ q639 (HeckeWeil.Money.protectCut _ q645 q1026) :)
   have q1029 := And.intro (Classical.byContradiction q624) (Classical.byContradiction q1028)
   exact And.intro (Classical.byContradiction q117) (And.intro (Classical.byContradiction q138) q1029))

end OAI.NumberTheory.ShaFiniteness.Arch

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth Filter

lemma Sized.dyadic_atTop {n j : ℕˢ} {a : ℝ} (hj : Sized n j a) {P : ℕ → Prop}
    (h : ∀ᶠ k in atTop, (∃ l : ℕ, k = 2^l) → P k) : (Transfer.Prog.readProp ((_ : PUnit.{1}) × ℕ) (fun ρ => P (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j)) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  have hl : (std (m : ℝ) : ℝˢ) ≤ j := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast j
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Step.one q5
                                          have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                          let q10 := Tropic.Op.sub q5 (std (Nat.cast m)) q2
                                          let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast m)) fun h => q10) }
                                          have q12 := Tropic.spot_intro q5 q11 2 (std (Nat.cast m)) 7 rfl rfl
                                          have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Tropic.Op.subRow q5 (std (Nat.cast m)) q2)
                                          have q14 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                          have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q23 := Tropic.Step.two q5
                                          have q24 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q2 q6) (Iff.refl (¬Grow 2 q2 1)) (large hj)
                                          have q25 := fun (q20 : Tropic.Good q5 true true q2) => have q21 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast j) q20 :); (Tropic.Step.cmp_z _ _ _ _ q24 q21 :)
                                          have q32 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 1)))))) 7 rfl rfl
                                          have q34 := fun (q1 : ¬std (Nat.cast m) ≤ q2) => have q17 := (fun (q15 : ¬Tropic.Good q5 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 q10 q15)) :);
                                            have q18 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) (Classical.byContradiction q17) :); have q27 := (fun (q9 : ¬Tropic.Promo q5 true q2 (std (Nat.cast m))) =>
                                            have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q9) (Tropic.Pack.spot (Nat.pow 7 3)) q18 :);
                                            (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                            (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _
                                            (Classical.byContradiction q27) :); have q29 := (Tropic.Step.cmp_link _ q23 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q24) :); have q30 := (Tropic.Mag.weak _ _ _ q23 _ _ q12 _ _
                                            (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (And.left (trop_std (Nat.cast m))) q29 (Tropic.Mag.rootMark q5 q23) :); have q31 := (Tropic.Mag.weak _ _ _ q23 _ _
                                            (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 q28 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q5 q23) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q24 q8 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q32 :); (Tropic.Mag.finish _ _ q33 :)
                                          exact Classical.byContradiction q34)
  have hd := hj.dyadic
  (suffices q0 : ∀ {j : ℕ}, LE.le (α := ℝ) (Nat.cast m) (Nat.cast j) → (∃ (k : ℕ), j = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) k) → P j from (by
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Nat.cast m)) _ (fun i => Nat.cast m) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast m)) :);
        have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast j) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q7 :); have q27 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast m) (Nat.cast (q2 (q9.run i)))) => have q17 := (fun (q11 : Obj.El (fixed ℕ)) (q12 : Reidx q9.stage)
        (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q11) _ (@Transfer.Prog.models_push _ _ _ _ _ q11 _ q13 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q14) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q9) q12) q15 :) :); have q18 := (@Transfer.tr_ex q9.stage (fixed ℕ) (fun i => ℕ)
        ((fun k => j = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i k => q2 (q9.run i) = Nat.cast 2 ^ k :) (@Transfer.tr_std q9.stage Type ℕ) q17 :); have q26 := (fun (q19 : Reidx q9.stage) (q20 : (∀ (i : ShelfModel.Sample), ∃ k, q2 (q9.run
        (q19.run i)) = Nat.cast 2 ^ k :)) => have q22 := (fun (q21 : ShelfModel.Sample) => q0 (q10 (q19.run q21)) (q20 q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q9.run (q19.run i)))
        (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q9) q19) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => P ρ.2) _ _ q23 :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q24 q22) :) :);
        (Transfer.dischargeProof _ _ _ hd _ q18 q26 :) :); (Transfer.dischargeProof _ _ _ hl _ q8 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
      exact Transfer.doneClose _ _ q30); clear j hj hl hd; intro j hl hd)
  exact hm _ (by exact_mod_cast hl) hd

end OAI.NumberTheory.ShaFiniteness
