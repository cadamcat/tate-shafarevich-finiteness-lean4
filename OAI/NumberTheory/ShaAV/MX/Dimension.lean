-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Sizes
public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.Taylor.Weight

/-!
# Hilbert dimension versus packet slot count
-/

public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness Filter


namespace DynData

variable {X : AV} (A : DynData X)

include A in lemma dim_pos : 0 < X.g := A.dim ▸ A.u.dim_pos
set_option maxHeartbeats 4000000 in
private lemma amplification (l : ℕ) :
    (1 + 24 / (A.T l : ℝ)) ^ X.g ≤ 1 + A.defect l := by
  rw [← A.dim]
  let x := 24 / (A.T l : ℝ)
  have hx : 0 ≤ 1 + x := by positivity
  apply le_trans <| pow_le_pow_left₀ hx
    (show 1 + x ≤ Real.exp x by rw [add_comm]; exact Real.add_one_le_exp _) A.u.dim
  rw [← Real.exp_nat_mul]
  have h₁ : (A.u.dim : ℝ) * x ≤ A.defect l / 2 := by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : ℝ := Nat.cast A.u.dim
                                                      let q3 := defect A l
                                                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q5 : ℝ := Nat.cast (T A l)
                                                      let q6 := A.u.base
                                                      let q7 := Real.log (Nat.cast (Param.r q6))
                                                      have q8 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q7
                                                      have q9 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q10 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q9 2
                                                      have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
                                                      have q17 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q16
                                                      have q23 := fun (q11 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        (q12 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                        have q14 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q11 :); have q15 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q12 :); have q21 := (fun
                                                        (q13 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q18 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q17 q13 :); have q19 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q15 q18 :);
                                                        have q20 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q14 q19 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q20 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q21 :)
                                                      have q24 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q23 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                      have q25 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q10 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q24
                                                      have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                                      have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                                      have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      have q29 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                                      have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q29 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                      have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q27 q30
                                                      have q32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q31 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                      have q33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q26 q32
                                                      have q34 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q33
                                                      let q35 : ℝ := Nat.cast q6.t
                                                      have q36 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q35
                                                      have q37 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q34 q36
                                                      have q38 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q37 (Param.t_big q6)
                                                      have q39 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q38
                                                      have q40 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q25 q39
                                                      let q42 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q35)
                                                      let q43 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q35
                                                      have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q42) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q43)
                                                      let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q7
                                                      have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q46
                                                      have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q43) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q42)
                                                      have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q49
                                                      have q56 := fun (q41 : q42 = q43) (q44 : q42 ≤ q7) => have q51 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q50 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q41) :);
                                                        have q54 := (fun (q45 : q7 < q43) => have q52 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q42 q7 q50
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q47 _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)) q44) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q7 q43
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q47 _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)) q48 q45) :);
                                                        have q53 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q51 q52 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q53 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q54 :)
                                                      have q57 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q35 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q58 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                      have q59 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q57 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q58)
                                                      have q60 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q35 q58
                                                      have q61 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q6))
                                                      have q62 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q6.t
                                                      have q63 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q62 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                                        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q35 q35 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q36))
                                                      have q64 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q61 q63
                                                      have q65 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q64 (Param.r_eq q6)
                                                      have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q60 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q65)
                                                      have q67 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q56 q59 q66
                                                      have q68 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q7) q40 q67
                                                      have q69 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q8 q68
                                                      have q70 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q69
                                                      have q71 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 100
                                                      have q72 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                                                      have q73 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                                        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q7 _)) q72
                                                      have q74 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q73 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                      let q75 := q7 * 100
                                                      have q76 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q75 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q71 q74
                                                      have q77 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q76 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
                                                      have q78 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q77 (@T_bounds X A l)
                                                      have q79 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) q70 q78
                                                      have q80 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q5) q79
                                                      let q82 := q5⁻¹
                                                      let q83 := q82 * q2
                                                      have q90 := fun (q81 : q83 ≤ 0) (q84 : 0 < q2) => have q88 := (fun (q85 : 0 < q82) => have q86 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q85 q84 :);
                                                        (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q86 q81 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q88 :)
                                                      let q92 := q7 * q82
                                                      let q94 := Real.log q2
                                                      let q95 := q35 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
                                                      let q96 := Real.log q95
                                                      let q97 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q3)
                                                      let q98 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0 * q83
                                                      let q99 := Real.log q98
                                                      let q100 := Real.log q3
                                                      let q101 := Real.log q83
                                                      let q102 := Real.log q82
                                                      let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q96
                                                      let q104 := Real.log q35
                                                      let q105 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q92
                                                      have q135 := fun (q128 : 0 < q83) (q129 : 0 ≤ q2) => have q133 := (fun (q130 : q82 ≤ 0) => have q131 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q130 q129 :);
                                                        (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q131 q128 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q133 :)
                                                      have q137 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 1 q3
                                                      have q138 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q92
                                                      have q144 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 23 0 q83
                                                      have q152 := fun (q91 : 0 < q7 → 0 < q82 → 0 < q92) (q93 : q94 ≤ q96 → Real.log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q43 ≤ q7 → Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1 → q97 < q99 → q97 = Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + q100 → q99 = Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0) + q101 → q101 = q102 + q94 → q7 ≤ q42 → q42 = q43 → q103 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q104 → 0 ≤ q82 → Real.log 1 ≤ q94 → OAI.NumberTheory.HeckeWeil.Money.scale 19021
                                                        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) → OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 6493 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0) = OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0) → Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) → Real.log 1 = 0 → 0 ≤ q35 → q105 ≤ q3 → q92 ≤ 0)
                                                        (q106 : 0 < q7) (q107 : q94 ≤ q96) (q108 : Real.log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q109 : q43 ≤ q7) (q110 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q111 : q7 ≤ q42) (q112 : q42 = q43)
                                                        (q113 : q103 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q104) (q114 : 0 ≤ q82) (q115 : Real.log 1 ≤ q94) (q116 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                                                        (q117 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 6493 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q118 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0) = OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) (q119 : Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
                                                        (q120 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) (q121 : Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (q122 : Real.log 1 = 0) (q123 : 0 ≤ q35)
                                                        (q124 : q105 ≤ q3) (q125 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q3 < q98) (q126 : 0 ≤ q2) => have q150 := (fun (q127 : 0 < q83) =>
                                                        have q136 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q135 q127 q126 :); have q139 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q138 (q91 q106 q136) :);
                                                        have q140 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q139 q124 :); have q141 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q137 q140 :);
                                                        have q142 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q141 q125 :); have q143 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q141 :);
                                                        have q145 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q144 q127 :); have q146 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q145 :);
                                                        have q147 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q127 :);
                                                        have q148 := (q93 q107 q108 q109 q110 q142 q143 q146 q147 q111 q112 q113 q114 q115 q116 q117 q118 q119 q120 q121 q122 q123 q124 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _
                                                        (q91 q106 q136) q148 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q150 :)
                                                      have q163 := fun (q156 : q92 ≤ 0) (q157 : 0 < q82) => have q161 := (fun (q158 : 0 < q7) => have q159 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q158 q157 :);
                                                        (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q159 q156 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q161 :)
                                                      have q168 := fun (q153 : 0 < q7) (q154 : 0 < q82) => have q166 := (fun (q155 : q92 ≤ 0) => have q164 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q163 q155 q154 :);
                                                        (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q153 q164 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q166 :)
                                                      have q169 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q168
                                                      have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600008432 409600008192 (Real.log 1)
                                                      have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27213 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q194
                                                      let q196 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q97
                                                      let q197 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q100
                                                      let q198 := q196 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + q197)
                                                      have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q195
                                                      let q200 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q101
                                                      let q201 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q102 + q200
                                                      let q202 := OAI.NumberTheory.HeckeWeil.Money.scale 409600000000 q94
                                                      let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q99
                                                      let q204 := q203 + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0))
                                                      let q205 := q201 + (q202 + q204)
                                                      have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q205 _ q199
                                                      let q207 := Real.log q7
                                                      let q208 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q207
                                                      let q209 := q208 + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                      let q210 := Real.log q92
                                                      let q211 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q210
                                                      let q212 := Real.log q105
                                                      let q213 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q212
                                                      let q214 := q211 + (q213 + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000 q96)
                                                      let q215 := q209 + q214
                                                      let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q104
                                                      let q217 := Real.log q43
                                                      let q218 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q217
                                                      let q219 := OAI.NumberTheory.HeckeWeil.Money.scale 4336 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q218
                                                      let q220 := q216 + q219
                                                      let q221 := q220 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))))
                                                      let q222 := q215 + q221
                                                      have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q206
                                                      have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 819200012528 4096 (Real.log 1)
                                                      have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 31309 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q225
                                                      have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q226
                                                      have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q205 _ q227
                                                      have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q228
                                                      have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27213 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 819200016624 (Real.log 1)) _ q230
                                                      have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q231
                                                      have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q205 _ q232
                                                      have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q233
                                                      have q235 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q234
                                                      have q236 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q229 q235
                                                      have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                                                      have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _ q237
                                                      have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q196 _ q238
                                                      have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 31309 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200012528 (Real.log 1)) _ q239
                                                      have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q205 _ q240
                                                      have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q241
                                                      have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                                                      have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))) _ q245
                                                      have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q220 _ q246
                                                      have q248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q215 _ q247
                                                      let q249 := q196 + (OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + q197)
                                                      let q250 := OAI.NumberTheory.HeckeWeil.Money.scale 31309 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200012528
                                                        (Real.log 1) + q249 + q205
                                                      have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q250 _ q248
                                                      let q252 := q220 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))))
                                                      have q253 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096 1 (q250 + (q215 + q252)) (q250 + (q215 + (q220 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))))))) (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q251
                                                      have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
                                                      have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))) _ q254
                                                      have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q255
                                                      have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q220 _ q256
                                                      have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q215 _ q257
                                                      have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q250 _ q258
                                                      have q260 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q253 q259
                                                      have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q252 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q209 _ q214 _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ q208 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 _)))
                                                      have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q250 _ q261
                                                      have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 23117 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1)) _ q264
                                                      have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q249 _ q265
                                                      have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q205 _ q266
                                                      let q268 := q208 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                      let q269 := q268 + q214
                                                      let q270 := q269 + q252
                                                      have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q267
                                                      let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 23117 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432
                                                        (Real.log 1) + q249
                                                      let q273 := q272 + q205
                                                      have q274 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096 2 (q273 + q270) (OAI.NumberTheory.HeckeWeil.Money.scale 31309 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1) + q249 + q205 + q270) (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q271
                                                      have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 819200008432 4096 (Real.log 1)
                                                      have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 31309 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q275
                                                      have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q249 _ q276
                                                      have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q205 _ q277
                                                      have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q278
                                                      have q280 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q274 q279
                                                      have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q273 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q252 _ q269 _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ q220 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ _ _ q255)))
                                                      have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0))
                                                      have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q283
                                                      have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q202 _ q284
                                                      have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q285
                                                      have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q272 _ q286
                                                      let q288 := q269 + (q220 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096
                                                        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))))
                                                      have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q288 _ q287
                                                      have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 23117 12288 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1)) _ q290
                                                      have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q249 _ q291
                                                      let q293 := q203 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0))
                                                      let q294 := q202 + q293
                                                      let q295 := q201 + q294
                                                      have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q295 _ q292
                                                      have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q288 _ q296
                                                      let q298 := OAI.NumberTheory.HeckeWeil.Money.scale 35405 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432
                                                        (Real.log 1) + q249
                                                      let q299 := q298 + q295
                                                      have q300 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096 3 (q272 + q295 + q288) (q299 + q288) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q297
                                                      have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))
                                                      have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q301
                                                      have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q302
                                                      have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q220 _ q303
                                                      have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q304
                                                      have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q299 _ q305
                                                      have q307 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q300 q306
                                                      have q312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q268 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000000 _ _ q211 q96
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000000 _ _ q213 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000000 q96)))
                                                      let q313 := q220 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))))
                                                      have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q313 _ q312
                                                      have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q299 _ q314
                                                      let q316 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q96
                                                      let q317 := q213 + q316
                                                      let q318 := q211 + q317
                                                      let q319 := q268 + q318
                                                      let q320 := q299 + (q319 + q313)
                                                      have q321 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096 100000000 q320 (q299 + (q269 + q313)) q96 q315
                                                      have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))) _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q216 _ q219 q104 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q104))
                                                      have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q319 _ q322
                                                      have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q299 _ q323
                                                      let q325 := OAI.NumberTheory.HeckeWeil.Money.scale 8192 q104 + q219 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))))
                                                      let q326 := q319 + q325
                                                      have q327 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096 1 q320 (q299 + q326) q104 q324
                                                      have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q101
                                                      have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 q102) _ q329
                                                      have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q294 _ q330
                                                      have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q331
                                                      have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q332
                                                      have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q102
                                                      let q335 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q101
                                                      have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q335 _ q334
                                                      have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q294 _ q336
                                                      have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q337
                                                      have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q338
                                                      have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000 4096 q94
                                                      have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q293 _ q340
                                                      let q342 := OAI.NumberTheory.HeckeWeil.Money.scale 8192 q102
                                                      let q343 := q342 + q335
                                                      have q344 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q341
                                                      have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q344
                                                      have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q345
                                                      have q347 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q339 q346
                                                      have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q99
                                                      have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0))) _ q350
                                                      let q352 := OAI.NumberTheory.HeckeWeil.Money.scale 409600004096 q94
                                                      have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q351
                                                      have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q353
                                                      have q355 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q354
                                                      have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q355
                                                      let q357 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q99
                                                      have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q357 _ q283
                                                      have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q358
                                                      have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q359
                                                      have q361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q360
                                                      have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q361
                                                      have q363 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q342 _ q329
                                                      let q364 := q342 + q200
                                                      let q365 := q352 + (q357 + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0)))
                                                      have q366 := OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q343 q364 q365 q101 q363
                                                      have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q366
                                                      have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q367
                                                      have q369 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q362 q368
                                                      have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q100) _ q237
                                                      have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q196 _ q371
                                                      have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35405 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1)) _ q372
                                                      let q374 := q364 + q365
                                                      have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q374 _ q373
                                                      have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q375
                                                      have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q100
                                                      have q378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ q377
                                                      have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q196 _ q378
                                                      have q380 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35405 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1)) _ q379
                                                      have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q374 _ q380
                                                      have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q381
                                                      have q383 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q376 q382
                                                      have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q97
                                                      let q385 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q100
                                                      have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q385 _ q384
                                                      have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35405 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1)) _ q386
                                                      have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q374 _ q387
                                                      have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q388
                                                      have q391 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ q268 q318 q207
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ q208 _ q207 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q207)))
                                                      let q392 := OAI.NumberTheory.HeckeWeil.Money.scale 8192 q97 + q385
                                                      let q393 := OAI.NumberTheory.HeckeWeil.Money.scale 35405 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432
                                                        (Real.log 1) + q392
                                                      let q394 := q201 + q365
                                                      let q395 := q393 + q394
                                                      have q396 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _ q391
                                                      have q397 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q200 _ q334
                                                      have q398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q365 _ q397
                                                      have q399 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q393 _ q398
                                                      have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q399
                                                      have q401 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q396 q400
                                                      have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q210
                                                      have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q211 (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q210) q317 q210 q402
                                                      let q404 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q207
                                                      let q405 := q404 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                      have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q403
                                                      have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q406
                                                      have q408 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _ q407
                                                      have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                      have q415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ q414
                                                      let q416 := q404 + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                      have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q416 q405 q318 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) q415
                                                      have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q417
                                                      have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _ q418
                                                      have q420 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q419 q408
                                                      have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q317 _ q211 q212
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q213 _ q316 q212 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q212)))
                                                      have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q421
                                                      have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _ q422
                                                      have q425 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))) _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q219 q216 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ _ q218 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 240 4096 _)))
                                                      let q426 := q416 + (q211 + (OAI.NumberTheory.HeckeWeil.Money.scale 8192 q212 + q316))
                                                      have q427 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q425
                                                      have q428 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _ q427
                                                      have q429 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q428 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ q395 q104
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q313 q325 q426 q104 q322))
                                                      have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q217
                                                      have q431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 240 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q430
                                                      have q432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q431
                                                      have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))) _ q432
                                                      have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q433
                                                      have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _ q434
                                                      have q443 := fun (q436 : 0 < q92) (q437 : 0 ≤ q82) => have q441 := (fun (q438 : q7 ≤ 0) => have q439 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q438 q437 :);
                                                        (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q439 q436 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q441 :)
                                                      let q448 := OAI.NumberTheory.HeckeWeil.Money.scale 8192 q217
                                                      let q449 := q216 + (OAI.NumberTheory.HeckeWeil.Money.scale 240 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q448)
                                                      let q450 := q426 + (q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096
                                                        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))))
                                                      let q451 := q395 + q450
                                                      have q452 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4096 q451 (q395 + (q426 + (q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))))))) (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ q395 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ q426 _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ _ _ q303)))
                                                      have q453 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35405 6493 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q454 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1)) _ q453
                                                      have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q392 _ q454
                                                      have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q394 _ q455
                                                      have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q450 _ q456
                                                      let q458 := OAI.NumberTheory.HeckeWeil.Money.scale 41898 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432
                                                        (Real.log 1) + q392 + q394 + q450
                                                      have q459 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6493 q451 q458 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q457
                                                      have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 22877 19021 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1)) _ q461
                                                      have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q392 _ q462
                                                      have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q394 _ q463
                                                      have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q450 _ q464
                                                      let q466 := OAI.NumberTheory.HeckeWeil.Money.scale 22877 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432
                                                        (Real.log 1) + q392 + q394
                                                      let q467 := q466 + q450
                                                      have q468 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 19021 q467 q458 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q465
                                                      have q469 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))) _ q245
                                                      have q470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ q469
                                                      have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q470
                                                      have q472 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q466 _ q471
                                                      let q473 := q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))))
                                                      let q474 := q426 + q473
                                                      have q475 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4096 q467 (q466 + q474) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q472
                                                      have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22877 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1) + (q196 + q385)) _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q365 _ q201 q99 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q204 q352 q99
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q357 q203 _ q99 q350)))
                                                      have q478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q474 _ q477
                                                      have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22877 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1)) _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q385 _ q196 q100 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q197 _ q100 q377))
                                                      let q484 := q201 + (q352 + q204)
                                                      have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q483
                                                      let q486 := q416 + q318
                                                      have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q486 + q473) _ q485
                                                      have q491 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 240 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                      have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q448 _ q491
                                                      have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q492
                                                      have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))) _ q493
                                                      have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q486 _ q494
                                                      have q496 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22877 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008432 (Real.log 1) + q198 + q484) _ q495
                                                      have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 819200008432 240 (Real.log 1)
                                                      have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22877 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q497
                                                      have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q498
                                                      have q500 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q499
                                                      have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q486 + (q216 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q448) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))))) _ q500
                                                      have q509 := fun (q502 : 0 < q43) (q503 : 0 ≤ q35) => have q507 := (fun (q504 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                        have q505 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q504 q503 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q505 q502 :) :);
                                                        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q507 :)
                                                      have q513 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q430
                                                      have q514 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q513
                                                      have q515 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))) _ q514
                                                      have q516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q486 _ q515
                                                      let q517 := OAI.NumberTheory.HeckeWeil.Money.scale 22877 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200008672
                                                        (Real.log 1) + q198 + q484
                                                      have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q516
                                                      have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q207
                                                      have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q519
                                                      have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q416 q209 q318 q207 q520
                                                      let q522 := q216 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q218) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))))
                                                      have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q522 _ q521
                                                      have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q523
                                                      have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 819200004336 4336 (Real.log 1)
                                                      have q529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22877 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q528
                                                      have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q529
                                                      have q531 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q530
                                                      let q532 := q209 + q318
                                                      let q533 := q532 + q522
                                                      have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q533 _ q531
                                                      have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 22877 4336 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 819200004336 (Real.log 1)) _ q535
                                                      have q537 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q536
                                                      have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q537
                                                      have q539 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q533 _ q538
                                                      let q540 := OAI.NumberTheory.HeckeWeil.Money.scale 27213 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200004336
                                                        (Real.log 1) + q198
                                                      let q541 := q540 + q484
                                                      have q542 := OAI.NumberTheory.HeckeWeil.Money.payScale 4336 1 (OAI.NumberTheory.HeckeWeil.Money.scale 22877 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 819200004336 (Real.log 1) + q198 + q484 + q533) (q541 + q533) (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q539
                                                      have q543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)))) _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4336 _ q219 q216 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4336 _ _ q218 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4336 _)))
                                                      have q544 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q543
                                                      have q545 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q541 _ q544
                                                      have q546 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q542 q545
                                                      have q548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q540 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000000 _ _ q201 q94
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000000 _ q352 q204 q94 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 409600000000 q94)))
                                                      have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q532 + q221) _ q548
                                                      have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q209 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000000 q317 _ q211 q96
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000000 q316 _ q213 q96 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000000 q96)))
                                                      have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q221 _ q550
                                                      let q552 := q201 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096 q94 + q204)
                                                      have q553 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q540 + q552) _ q551
                                                      have q555 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600008432 409599995904 (Real.log 1)
                                                      have q556 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27213 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q555
                                                      have q557 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q556
                                                      have q558 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q552 _ q557
                                                      have q559 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q558
                                                      have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27213 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 409600008432 (Real.log 1) + q198) _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 409599995904 _ _ q201 q94 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409599995904 _ q202 q204 q94
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 409599995904 q94)))
                                                      have q561 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q560
                                                      have q570 := fun (q170 : q42 = q43 → 0 < q7 → q7 ≤ q42 → 0 < q43) (q171 : q94 ≤ q96) (q172 : Real.log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q173 : q43 ≤ q7) (q174 : Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q175 : q97 < q99) (q176 : q97 = Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + q100) (q177 : q99 = Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0) + q101) (q178 : q101 = q102 + q94) (q179 : q7 ≤ q42) (q180 : q42 = q43)
                                                        (q181 : q103 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q104) (q182 : 0 ≤ q82) (q183 : Real.log 1 ≤ q94) (q184 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                                                        (q185 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 6493 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q186 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 23 0) = OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) (q187 : Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
                                                        (q188 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) (q189 : Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (q190 : Real.log 1 = 0) (q191 : 0 ≤ q35)
                                                        (q192 : q105 ≤ q3) => have q224 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 409600008192 _) q223
                                                        (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q190) :); have q243 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q242
                                                        (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q189) :); have q244 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q224 q243 :);
                                                        have q263 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q262 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q188) :);
                                                        have q282 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q280 q281 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q187) :);
                                                        have q308 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q289 q307 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q186) :);
                                                        have q309 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q282 q308 :); have q310 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q263 q309 :);
                                                        have q311 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q244 q310 :); have q328 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q321 q327
                                                        (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q103 _ q181) :); have q348 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q333 q347
                                                        (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q101 _ q178) :); have q349 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q328 q348 :);
                                                        have q370 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q356 q369 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q99 _ q177) :);
                                                        have q390 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q383 q389 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q97 _ q176) :);
                                                        have q460 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q452 q459 q185 :); have q476 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q468 q475 q184 :);
                                                        have q479 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ q466 q474 q97
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ _ q394 q97 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q392 _ q97 q386))) q478 q175 :);
                                                        have q480 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q476 q479 :); have q481 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q460 q480 :);
                                                        have q547 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q534 q546 q172 :); have q554 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q549 q553 q171 :);
                                                        have q562 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q559 q561 q183 :); have q563 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q554 q562 :);
                                                        have q564 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q547 q563 :); have q568 := (fun (q193 : 0 < q92) =>
                                                        have q409 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q401 q408 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q210 _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP q7 q82 q193)) :); have q410 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q390 q409 :);
                                                        have q411 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q370 q410 :); have q412 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q349 q411 :);
                                                        have q413 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q311 q412 :); have q424 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q420 q423
                                                        (@OAI.NumberTheory.HeckeWeil.Money.flipEq q212 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q92 (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q92 q105 q138 q193))) :);
                                                        have q444 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q443 q193 q182 :); have q445 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q170 q180 q444 q179) :);
                                                        have q446 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q429 q435 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q445) :);
                                                        have q447 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q424 q446 :); have q482 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q447 q481 :);
                                                        have q488 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q138 q193 :); have q489 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q488 q192 :);
                                                        have q490 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q474 _ q212
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ q426 q473 q212 q421)) q487 q489 :); have q510 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q509 (q170 q180 q444 q179) q191 :);
                                                        have q511 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q9 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q510 q174 :);
                                                        have q512 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q496 q501 q511 :); have q525 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q518 q524
                                                        (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q43 q217 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q43) _ q7 q207 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q7)
                                                        (q170 q180 q444 q179) q173) :); have q526 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q512 q525 :); have q527 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q490 q526 :);
                                                        have q565 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q527 q564 :); have q566 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q482 q565 :);
                                                        have q567 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q413 q566 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q567 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q568 :)
                                                      have q576 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q43) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q42)
                                                      have q577 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q576
                                                      have q578 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q42) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q43)
                                                      have q579 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q578
                                                      have q586 := fun (q571 : q42 = q43) (q572 : 0 < q7) (q573 : q7 ≤ q42) => have q575 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q571 :);
                                                        have q580 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q577 q579 q575 :); have q581 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q580
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q47 _ _ q7
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)) q572) :); have q584 := (fun (q574 : q43 ≤ 0) => have q582 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q43 q578) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q574)
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q7 q42 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q47 _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)) q577 q573) :);
                                                        have q583 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q581 q582 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q583 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q584 :)
                                                      have q587 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q586
                                                      have q588 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q570 q587
                                                      have q589 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q95
                                                      have q590 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q27 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                      have q591 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q590 (And.left (ParamV.dim_bounds A.u))
                                                      have q592 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q591
                                                      let q594 : ℝ := Nat.cast A.u.Y
                                                      have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q594
                                                      have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q95) _ q597
                                                      have q599 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _ q598
                                                      have q600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q594) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q95)
                                                      have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _ q600
                                                      have q607 := fun (q593 : q594 ≤ q95) (q595 : q2 ≤ q594) => have q602 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q599 q601 q593 :); have q605 := (fun (q596 : q95 < q2) =>
                                                        have q603 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q95 q2 q601 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q2
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)) q596) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q2 q594 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q2
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)) q599 q595) :); have q604 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q602 q603 :);
                                                        (OAI.NumberTheory.HeckeWeil.Money.crash _ q604 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q605 :)
                                                      have q608 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q594
                                                      have q609 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
                                                      have q610 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
                                                      have q611 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                                                      have q612 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                                                      have q613 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                                      have q614 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q612 q613
                                                      have q615 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                      have q616 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                      have q617 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q615 q616
                                                      have q618 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q614 q617
                                                      have q619 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q611 q618
                                                      have q620 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q619
                                                      have q621 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
                                                      have q622 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q620 q621
                                                      have q623 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q27 q622
                                                      have q624 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                      have q625 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q623 q624
                                                      have q626 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q610 q625
                                                      have q627 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q609 q626
                                                      have q628 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q36 q627
                                                      have q629 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q608 q628
                                                      have q630 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q629 (ParamV.y_small A.u)
                                                      have q631 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q607 q630 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ q2 q594
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q608) (@And.right _ _ (ParamV.dim_bounds A.u)))
                                                      have q632 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) _ _ _ q589 q592 q631
                                                      have q633 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q9 1
                                                      have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
                                                      have q640 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q639
                                                      have q646 := fun (q634 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        (q635 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                        have q637 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q634 :); have q638 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q635 :); have q644 := (fun
                                                        (q636 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q641 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q640 q636 :); have q642 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q638 q641 :);
                                                        have q643 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q637 q642 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q643 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q644 :)
                                                      have q647 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q646 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                      have q648 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q633 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q647
                                                      have q658 := fun (q649 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        (q650 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                        have q652 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q649 :); have q653 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q650 :); have q656 := (fun (q651 : 1 ≤ Real.log
                                                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q654 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q653 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q651) :); have q655 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q652 q654 :);
                                                        (OAI.NumberTheory.HeckeWeil.Money.crash _ q655 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q656 :)
                                                      have q659 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q658 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                      have q660 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q36
                                                      have q661 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q660
                                                      have q662 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
                                                      have q663 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q5) q662
                                                      have q664 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q591
                                                      have q665 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                      have q666 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
                                                      have q667 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 23 1 3 2 rfl
                                                      have q668 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
                                                      have q669 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
                                                      have q670 := OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 1
                                                      have q671 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (ParamV.L A.u) q5
                                                      have q672 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q82
                                                      have q673 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr q75 _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q72) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q7 _)) q672
                                                      have q674 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) q7 q82
                                                      have q675 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q673 q674
                                                      have q676 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (q75 * q82) _ q671 q675
                                                      have q677 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q676 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                                                      have q678 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q677 (@And.left _ _ (@defect_bounds X A l))
                                                      have q679 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                        (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q82 q82 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 23) q672))
                                                      have q680 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q679 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q98 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 _)
                                                        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q82 q2))
                                                      have q681 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q3 2
                                                      have q682 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                      have q683 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q682
                                                      have q684 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
                                                      have q685 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q683 q684
                                                      have q686 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q685
                                                      have q687 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                                                      have q688 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q686 q687
                                                      have q689 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q681 q688
                                                      have q690 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q680 q689
                                                      have q693 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                      have q697 := fun (q1 : ¬q2 * x ≤ q3 / 2) => have q691 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q690 q1 :);
                                                        have q692 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q691 :); have q694 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q152 q169 q588 q68 q632 q648 q67 q659
                                                        (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q60 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q65))
                                                        (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q65)) q59 q661 q663 q664 q665 q666 q667 q668 q669 q670 Real.log_one q660 q678 q692 q693 :);
                                                        have q695 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q90 q694 q592 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q80 q695 :)
                                                      exact Classical.byContradiction q697)
  refine le_trans (Real.exp_le_exp.mpr h₁) ?_
  refine le_trans (Real.exp_bound_div_one_sub_of_interval (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               have q3 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (defect A l) 2
                                                               have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (defect A l)
                                                               have q5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                               have q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q5
                                                               have q7 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
                                                               have q8 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q6 q7
                                                               have q9 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q4 q8
                                                               have q10 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (defect A l) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                                                               have q11 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q9 q10
                                                               have q12 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q3 q11
                                                               have q13 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q12
                                                               have q16 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (Nat.cast (T A l))
                                                               have q17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (T A l))
                                                               have q18 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q17
                                                               have q19 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q16 q18
                                                               have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast A.u.dim)
                                                               have q21 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q20
                                                               have q22 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q19 q21
                                                               have q23 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 23 0 _) q22
                                                               have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 22)
                                                               have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 24 (Nat.cast (T A l))
                                                               have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 23
                                                               have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr ((Nat.cast (T A l))⁻¹)
                                                               have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q26 q27
                                                               have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q25 q28
                                                               have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q20 q29
                                                               have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ _))
                                                               have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q31 q12
                                                               have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q32 h₁
                                                               have q34 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q23 q33
                                                               have q36 := fun (q1 : ¬0 ≤ defect A l / 2) => have q14 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q13 q1 :);
                                                                 have q15 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q14 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q15 q34 :)
                                                               exact Classical.byContradiction q36)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                          let q2 := defect A l
                                                                                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                          let q4 := A.u.base
                                                                                                          let q5 := Real.log (Nat.cast (Param.r q4))
                                                                                                          have q15 := fun (q6 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q7 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                                                                            have q9 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q6 :);
                                                                                                            have q10 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69310000 _)))
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q7 :); have q13 := (fun (q8 : Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q11 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 138630000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q8) q10 :);
                                                                                                            have q12 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q9 q11 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q12 :) :);
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q13 :)
                                                                                                          have q16 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q15 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                                                                          have q17 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                                                                                          have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                                                                                          have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                          have q20 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                                                                                          have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                                                          have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q18 q21
                                                                                                          have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                                                                          have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q17 q23
                                                                                                          have q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q24
                                                                                                          let q26 : ℝ := Nat.cast q4.t
                                                                                                          have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q26
                                                                                                          have q28 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q25 q27
                                                                                                          have q29 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q28 (Param.t_big q4)
                                                                                                          have q30 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q29
                                                                                                          have q31 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q16 q30
                                                                                                          let q33 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q26)
                                                                                                          let q34 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q26
                                                                                                          have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q33) _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q34)
                                                                                                          let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
                                                                                                          have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q37
                                                                                                          have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q34) _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q33)
                                                                                                          have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q40
                                                                                                          have q47 := fun (q32 : q33 = q34) (q35 : q33 ≤ q5) => have q42 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q39 q41
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q32) :); have q45 := (fun (q36 : q5 < q34) =>
                                                                                                            have q43 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q33 q5 q41
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q38 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q35)
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q5 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q38 _ _ q5
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q39 q36) :);
                                                                                                            have q44 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q42 q43 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q44 :) :);
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q45 :)
                                                                                                          have q48 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q26 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                          have q49 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                                                                          have q50 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q48 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q49)
                                                                                                          have q51 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q26 q49
                                                                                                          have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q4))
                                                                                                          have q53 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q4.t
                                                                                                          have q54 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q53 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q26 q26
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q27))
                                                                                                          have q55 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q52 q54
                                                                                                          have q56 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q55 (Param.r_eq q4)
                                                                                                          have q57 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q51 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q56)
                                                                                                          have q58 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q47 q50 q57
                                                                                                          have q59 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) q31 q58
                                                                                                          let q64 := Real.log q2
                                                                                                          let q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q5
                                                                                                          let q66 := q65 ^ 90
                                                                                                          let q67 := Real.log q66⁻¹
                                                                                                          let q71 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q2)
                                                                                                          let q73 := Real.log q26
                                                                                                          let q86 := Real.log q66
                                                                                                          let q88 := Real.log q65
                                                                                                          have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 q88
                                                                                                          let q92 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q86
                                                                                                          have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q92 _ q91
                                                                                                          let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q67
                                                                                                          let q95 := q94 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                          have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q93
                                                                                                          let q97 := Real.log q34
                                                                                                          let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 q97
                                                                                                          let q99 := OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 q73
                                                                                                          let q100 := q98 + q99
                                                                                                          let q101 := q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                                          have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q96
                                                                                                          let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q71
                                                                                                          let q104 := q103 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                                                                                                          let q105 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q64
                                                                                                          let q106 := Real.log q5
                                                                                                          let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 q106
                                                                                                          let q108 := q105 + (q107 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
                                                                                                          let q109 := q104 + q108
                                                                                                          let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000
                                                                                                            (Real.log 1)) + q109
                                                                                                          have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q102
                                                                                                          let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q88
                                                                                                          let q113 := q112 + q92
                                                                                                          let q114 := OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 q88 + q92
                                                                                                          have q115 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 90 (q110 + (q113 + q95 + q101)) (q110 + (q114 + q95 + q101)) q88 q111
                                                                                                          have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q113 _ q95 q86
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q92 _ q112 q86
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q86)))
                                                                                                          have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q116
                                                                                                          have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q67
                                                                                                          have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q119
                                                                                                          have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q112 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q86) _ q120
                                                                                                          have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q121
                                                                                                          have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q122
                                                                                                          have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q86
                                                                                                          have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q124
                                                                                                          let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q67
                                                                                                          let q127 := q126 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                                                          have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q127 _ q125
                                                                                                          have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q128
                                                                                                          have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q129
                                                                                                          have q131 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q130
                                                                                                          have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                                                          have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q134
                                                                                                          have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000
                                                                                                            (Real.log 1)) _ q135
                                                                                                          have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q136
                                                                                                          let q138 := q113 + q127
                                                                                                          let q139 := q138 + q101
                                                                                                          have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q137
                                                                                                          let q141 := OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000
                                                                                                            (Real.log 1)) + q109
                                                                                                          let q142 := q141 + q139
                                                                                                          have q143 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q142
                                                                                                            (q110 + q139) 1 q140
                                                                                                          have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1843200000 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                          have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1) _ q144
                                                                                                          have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000
                                                                                                            (Real.log 1)) _ q145
                                                                                                          have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q146
                                                                                                          have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q147
                                                                                                          have q149 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 1 q142
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3686400000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000
                                                                                                            (Real.log 1)) + q109 + q139) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q148
                                                                                                          have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1843200000 1843200000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                                                          have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q151
                                                                                                          have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q152
                                                                                                          have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q153
                                                                                                          have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q154
                                                                                                          have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3706880000 3686400000 (Real.log 1)
                                                                                                          have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q159
                                                                                                          have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q160
                                                                                                          have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q161
                                                                                                          let q163 := q138 + (q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                                          have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q162
                                                                                                          have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7393280000 (Real.log 1))) _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q104 q108 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q103 _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 _)))
                                                                                                          have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q166
                                                                                                          have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7393280000 20480000 (Real.log 1)
                                                                                                          have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q168
                                                                                                          have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q169
                                                                                                          let q171 := q103 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                                                                                                          let q172 := q171 + q108
                                                                                                          have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q170
                                                                                                          have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q173
                                                                                                          have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000 20480000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                          have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7413760000 (Real.log 1)) _ q175
                                                                                                          have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q176
                                                                                                          have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q177
                                                                                                          have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q178
                                                                                                          have q180 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q179
                                                                                                          have q181 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q174 q180
                                                                                                          have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                                                                                                          have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q184
                                                                                                          have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q185
                                                                                                          have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q186
                                                                                                          have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q187
                                                                                                          let q189 := OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7413760000
                                                                                                            (Real.log 1)) + q172
                                                                                                          have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q188
                                                                                                          let q191 := q138 + (q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                                          have q192 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 1 (q189 + q191)
                                                                                                            (q189 + (q138 + (q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q190
                                                                                                          have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                                          have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q193
                                                                                                          have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q194
                                                                                                          have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q195
                                                                                                          have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q196
                                                                                                          have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q197
                                                                                                          have q199 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q192 q198
                                                                                                          have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1843200000 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                                          have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q200
                                                                                                          have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q105 _ q201
                                                                                                          have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q171 _ q202
                                                                                                          have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7413760000
                                                                                                            (Real.log 1))) _ q203
                                                                                                          have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q191 _ q204
                                                                                                          have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000 3686400000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                          have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q207
                                                                                                          have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q208
                                                                                                          let q210 := q107 + OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                                          let q211 := q105 + q210
                                                                                                          let q212 := q171 + q211
                                                                                                          have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ q209
                                                                                                          have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q191 _ q213
                                                                                                          let q215 := OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) + q212
                                                                                                          have q216 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 2 (q215 + q191)
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) + q212 + q191) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q214
                                                                                                          have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5570560000 1843200000 (Real.log 1)
                                                                                                          have q218 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q217
                                                                                                          have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q218
                                                                                                          have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ q219
                                                                                                          have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q191 _ q220
                                                                                                          have q222 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q216 q221
                                                                                                          have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q193
                                                                                                          have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q223
                                                                                                          have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q224
                                                                                                          have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q225
                                                                                                          have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q215 _ q226
                                                                                                          have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q71
                                                                                                          have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ q229
                                                                                                          have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q230
                                                                                                          have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1))) _ q231
                                                                                                          let q233 := q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                                          let q234 := q138 + q233
                                                                                                          have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q232
                                                                                                          have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                                                                                                          let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q71
                                                                                                          have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q236
                                                                                                          have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q238
                                                                                                          have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1))) _ q239
                                                                                                          have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q240
                                                                                                          have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q64
                                                                                                          have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q210 _ q242
                                                                                                          let q244 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q64
                                                                                                          let q245 := q237 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                                                                                                          have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q211 (q244 + q210) q245 q64 q243
                                                                                                          have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1))) _ q246
                                                                                                          have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q247
                                                                                                          have q249 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q241 q248
                                                                                                          let q255 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q106
                                                                                                          have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _ q200
                                                                                                          have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q244 _ q256
                                                                                                          have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q245 _ q257
                                                                                                          have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1))) _ q258
                                                                                                          have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q259
                                                                                                          have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 q106
                                                                                                          have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q261
                                                                                                          have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 (q255 + OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) q210 q244 q106 q262
                                                                                                          have q264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q245 _ q263
                                                                                                          have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1))) _ q264
                                                                                                          have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q265
                                                                                                          have q267 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q260 q266
                                                                                                          have q268 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q5
                                                                                                          let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q73
                                                                                                          have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q98 + q272 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log
                                                                                                            (Real.exp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ q127 q114 _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q126 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 _)))
                                                                                                          let q274 := q255 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                                                                          let q275 := q244 + q274
                                                                                                          let q276 := q245 + q275
                                                                                                          let q277 := OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) + q276
                                                                                                          have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q273
                                                                                                          have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 q73
                                                                                                          have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ q279
                                                                                                          have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q280
                                                                                                          have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q114 + q127) _ q281
                                                                                                          have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q282
                                                                                                          have q284 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q278 q283
                                                                                                          have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1843200000 1843200000 q97
                                                                                                          have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q272 _ q285
                                                                                                          have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q286
                                                                                                          let q288 := q114 + (q126 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                                          have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q287
                                                                                                          have q290 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q289
                                                                                                          have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1
                                                                                                          have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q294
                                                                                                          have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) _ q295
                                                                                                          have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q296
                                                                                                          let q298 := OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 q97
                                                                                                          let q299 := q298 + q272
                                                                                                          let q300 := q288 + (q299 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                                          have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q297
                                                                                                          let q302 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) + q276 + q300
                                                                                                          have q303 := OAI.NumberTheory.HeckeWeil.Money.payScale 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005947607476 6931 q302
                                                                                                            (q277 + q300) 1 q301
                                                                                                          have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                          have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q304
                                                                                                          have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q305
                                                                                                          have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q306
                                                                                                          have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q307
                                                                                                          let q309 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118952129040000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) + q276 + q300
                                                                                                          have q310 := OAI.NumberTheory.HeckeWeil.Money.payScale 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005947607476 10000 q302 q309
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q308
                                                                                                          have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059484634210000 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059467494830000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                          have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q312
                                                                                                          have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q313
                                                                                                          have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q314
                                                                                                          have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q315
                                                                                                          let q317 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059484634210000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) + q276 + q300
                                                                                                          have q318 := OAI.NumberTheory.HeckeWeil.Money.payScale 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005946749483 10000 q317 q309
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q316
                                                                                                          have q319 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1
                                                                                                          have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q319
                                                                                                          have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059484634210000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) _ q320
                                                                                                          have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q321
                                                                                                          have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q322
                                                                                                          let q324 := OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059484634210000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) + q276 + q300
                                                                                                          have q325 := OAI.NumberTheory.HeckeWeil.Money.payScale 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005946749483 6932 q317 q324 1 q323
                                                                                                          have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000 8559450000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                          have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q327
                                                                                                          have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q328
                                                                                                          have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q329
                                                                                                          have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q330
                                                                                                          let q332 := OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000
                                                                                                            (Real.log 1)) + q276
                                                                                                          let q333 := q332 + q300
                                                                                                          have q334 := OAI.NumberTheory.HeckeWeil.Money.payScale 450000 19021 q333 q324 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q331
                                                                                                          have q335 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q184
                                                                                                          have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q335
                                                                                                          have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q299 _ q336
                                                                                                          have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q337
                                                                                                          have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q332 _ q338
                                                                                                          let q340 := q288 + (q299 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                                                                          have q341 := OAI.NumberTheory.HeckeWeil.Money.payScale 450000 4096 q333 (q332 + q340) (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q339
                                                                                                          have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5550080000 20480000 (Real.log 1)
                                                                                                          have q347 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q346
                                                                                                          have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q347
                                                                                                          have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q348
                                                                                                          have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q340 _ q349
                                                                                                          have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ q229
                                                                                                          have q352 := OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q245 q104 q275 q71 q351
                                                                                                          have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5550080000
                                                                                                            (Real.log 1))) _ q352
                                                                                                          have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q340 _ q353
                                                                                                          let q356 := OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5550080000
                                                                                                            (Real.log 1)) + (q104 + q275)
                                                                                                          have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q279
                                                                                                          have q358 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q357
                                                                                                          have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q358
                                                                                                          have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ q359
                                                                                                          have q363 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5550080000 (Real.log 1))) _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q275 q104 q64
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q105 q244 q274 q64 q242))
                                                                                                          let q364 := q298 + q99 + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                                                                                                          have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q288 + q364) _ q363
                                                                                                          let q366 := OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5550080000
                                                                                                            (Real.log 1)) + (q104 + (q105 + q274))
                                                                                                          have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q366 _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q288 _ q364 q67
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q114 q67
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q126 q94 _ q67 q119)))
                                                                                                          have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ q285
                                                                                                          have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q369
                                                                                                          let q371 := q114 + (q94 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
                                                                                                          have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q370
                                                                                                          have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q366 _ q372
                                                                                                          have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5550080000 (Real.log 1))) _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ q108 q104 q106
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 q274 _ q105 q106
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1843200000 q255 q107 _ q106 q261)))
                                                                                                          let q375 := q371 + q101
                                                                                                          have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q374
                                                                                                          have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3706880000 1843200000 (Real.log 1)
                                                                                                          have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q378
                                                                                                          have q380 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q379
                                                                                                          have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q380
                                                                                                          have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q381
                                                                                                          have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000 3686400000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                          have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3706880000 (Real.log 1)) _ q383
                                                                                                          have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q384
                                                                                                          have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q385
                                                                                                          have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q386
                                                                                                          have q388 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 2
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                                                                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000
                                                                                                            (Real.log 1)) + q109 + q375) (q110 + q375) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q387
                                                                                                          have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ q95 q114 _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q94 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 _)))
                                                                                                          have q390 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q389
                                                                                                          have q391 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q388 q390
                                                                                                          have q392 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                          have q393 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q392 2
                                                                                                          have q401 := fun (q394 : 0 ≤ q34) (q395 : 0 < q26) => have q399 := (fun (q396 : Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 0) =>
                                                                                                            have q397 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulMP _ _ q396 q395 :);
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q397 q394 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q399 :)
                                                                                                          have q413 := fun (q60 : q33 = q34 → 0 < q5 → q5 ≤ q33 → 0 < q34)
                                                                                                            (q61 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → 0 ≤ Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q62 : q34 ≤ q5) (q63 : q64 ≤ q67) (q68 : q5 ≤ q33) (q69 : q33 = q34)
                                                                                                            (q70 : q71 = Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + q64) (q72 : Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q73)
                                                                                                            (q74 : 0 < q26) (q75 : Real.log 1 ≤ q71) (q76 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q77 : Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q78 : Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                                            (q79 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (q80 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
                                                                                                            (q81 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q82 : Real.log 1 = 0) (q83 : Real.log (Real.exp
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                                                            (q84 : OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                                                            (q85 : q67 = -q86) (q87 : q86 = OAI.NumberTheory.HeckeWeil.Money.scale 90 q88) (q89 : @LT.lt ℝ _ 0 1) =>
                                                                                                            have q118 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q115 q117 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q86 _ q87) :);
                                                                                                            have q132 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q123 q131
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q67 _ q85) :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q118 q132 :);
                                                                                                            have q150 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q143 q149 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q84) :);
                                                                                                            have q156 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q148 q155 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q83) :);
                                                                                                            have q157 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q150 q156 :);
                                                                                                            have q158 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q133 q157 :);
                                                                                                            have q165 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 3686400000 _) q164
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q82) :); have q182 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q167 q181
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q79) :); have q183 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q165 q182 :);
                                                                                                            have q206 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q199 q205 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q78) :);
                                                                                                            have q228 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q222 q227 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q77) :);
                                                                                                            have q250 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q235 q249
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q71 _ q70) :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q228 q250 :);
                                                                                                            have q252 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q206 q251 :);
                                                                                                            have q253 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q183 q252 :);
                                                                                                            have q254 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q253 :);
                                                                                                            have q311 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q303 q310 q81 :);
                                                                                                            have q326 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q318 q325 q80 :);
                                                                                                            have q342 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q334 q341 q76 :);
                                                                                                            have q343 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q326 q342 :);
                                                                                                            have q344 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q311 q343 :);
                                                                                                            have q355 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q350 q354 q75 :);
                                                                                                            have q361 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ q340 _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q288 _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q299 _ q152))) q360 q72 :);
                                                                                                            have q362 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q355 q361 :);
                                                                                                            have q368 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q365 q367 q63 :); have q411 := (fun (q90 : 0 < q5) =>
                                                                                                            have q269 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q268 q90 :);
                                                                                                            have q270 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q269 :);
                                                                                                            have q271 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q267
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 q234 _ _ q88
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1843200000 q138 _ q233 q88
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1843200000 q113 q114 q127 q88 q93)))
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q270) :); have q291 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _
                                                                                                            (q60 q69 q90 q68) :); have q292 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q284 q290
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q291) :); have q293 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q271 q292 :);
                                                                                                            have q345 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q293 q344 :);
                                                                                                            have q377 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q376 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q34 q97
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q34) _ q5 q106 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5)
                                                                                                            (q60 q69 q90 q68) q62) :); have q402 := (OAI.NumberTheory.HeckeWeil.Money.relax _ _ (q60 q69 q90 q68) :);
                                                                                                            have q403 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q401 q402 q74 :);
                                                                                                            have q404 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q393 q89
                                                                                                            (q61 q81 q403) :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q382 q391 q404 :);
                                                                                                            have q406 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q377 q405 :);
                                                                                                            have q407 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q368 q406 :);
                                                                                                            have q408 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q362 q407 :);
                                                                                                            have q409 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q345 q408 :);
                                                                                                            have q410 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q254 q409 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q410 :) :);
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q411 :)
                                                                                                          have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q34) _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q33)
                                                                                                          have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q419
                                                                                                          have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q33) _
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q34)
                                                                                                          have q422 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q421
                                                                                                          have q429 := fun (q414 : q33 = q34) (q415 : 0 < q5) (q416 : q5 ≤ q33) =>
                                                                                                            have q418 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q414 :);
                                                                                                            have q423 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q420 q422 q418 :);
                                                                                                            have q424 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q423 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q5
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q38 _ _ q5
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q415) :); have q427 := (fun (q417 : q34 ≤ 0) =>
                                                                                                            have q425 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q34 _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q34 q421) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q417)
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q5 q33 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q38 _ _ q5
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q420 q416) :);
                                                                                                            have q426 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q424 q425 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q426 :) :);
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q427 :)
                                                                                                          have q430 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q429
                                                                                                          have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
                                                                                                          have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q435
                                                                                                          have q442 := fun (q431 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q432 : 0 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) =>
                                                                                                            have q434 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 _))) q431 :); have q440 := (fun
                                                                                                            (q433 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                                                                            have q437 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 27724 _))) q436 q433 :);
                                                                                                            have q438 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q437 (@OAI.NumberTheory.HeckeWeil.Money.payLe 17724 _ _ _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ _ _
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 17724 _)) q432) :);
                                                                                                            have q439 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q434 q438 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q439 :) :);
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q440 :)
                                                                                                          have q443 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q442
                                                                                                          have q446 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 1 q2
                                                                                                          have q451 := fun (q444 : 0 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q2) => have q449 := (fun (q445 : q2 ≤ 0) =>
                                                                                                            have q447 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q446 q445 :);
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q447 q444 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q449 :)
                                                                                                          have q452 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q2 2
                                                                                                          have q453 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                                                                          have q454 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q453
                                                                                                          have q455 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
                                                                                                          have q456 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q454 q455
                                                                                                          have q457 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q456
                                                                                                          have q458 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                                                                                                          have q459 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q457 q458
                                                                                                          have q460 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q452 q459
                                                                                                          have q461 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ q460 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
                                                                                                          have q466 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (ParamV.L A.u ^ 90)
                                                                                                          have q467 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 90
                                                                                                          have q468 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 89
                                                                                                          have q469 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q65
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)) q468
                                                                                                          have q470 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q65 89
                                                                                                          have q471 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q469 q470
                                                                                                          have q472 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast
                                                                                                            (OfNat.ofNat (nat_lit 90)))) _ q467 q471
                                                                                                          have q473 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q472
                                                                                                          have q474 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q473
                                                                                                          have q475 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q474 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                                                                          have q476 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q466 q475
                                                                                                          have q477 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q476
                                                                                                          have q478 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q477 (@And.right _ _ (@defect_bounds X A l))
                                                                                                          have q482 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                                                                          have q483 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
                                                                                                          have q484 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
                                                                                                          have q485 := OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 1
                                                                                                          have q486 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                                                                          have q487 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q65 90
                                                                                                          have q490 := fun (q1 : ¬q2 / 2 < 1) => have q462 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q461 q1 :);
                                                                                                            have q463 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q462 :);
                                                                                                            have q464 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q463 :);
                                                                                                            have q465 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q451 q464 :);
                                                                                                            have q479 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q465 q478 :);
                                                                                                            have q480 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q464 :);
                                                                                                            have q481 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q463 :);
                                                                                                            have q488 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q413 q430 q443 q58 q479
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q51
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q56)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q56)) q50 q480
                                                                                                            (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q26
                                                                                                            (@Real.exp_pos _) q29) q30 q481 q482 q483 q484 q485 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower Real.log_one
                                                                                                            (@Real.log_exp _) q486 (Real.log_inv q66) q487 OAI.NumberTheory.HeckeWeil.Money.DB.onePos :);
                                                                                                            (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q59 q488 :)
                                                                                                          exact Classical.byContradiction q490))) ?_
  rw [div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := defect A l
                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q4 := A.u.base
                       let q5 := Real.log (Nat.cast (Param.r q4))
                       have q15 := fun (q6 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                         (q7 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                         have q9 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q6 :); have q10 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q7 :); have q13 := (fun (q8 : Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q11 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 138630000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q8) q10 :);
                         have q12 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q9 q11 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q12 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q13 :)
                       have q16 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q15 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                       have q17 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                       have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                       have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                       have q20 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                       have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                       have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q18 q21
                       have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                       have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q17 q23
                       have q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q24
                       let q26 : ℝ := Nat.cast q4.t
                       have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q26
                       have q28 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q25 q27
                       have q29 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q28 (Param.t_big q4)
                       have q30 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q29
                       have q31 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q16 q30
                       let q33 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q26)
                       let q34 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q26
                       have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q33) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q34)
                       let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
                       have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q37
                       have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q34) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q33)
                       have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q40
                       have q47 := fun (q32 : q33 = q34) (q35 : q33 ≤ q5) => have q42 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q39 q41 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q32) :); have q45 := (fun (q36 : q5 < q34) =>
                         have q43 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q33 q5 q41 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q38 _ _ q5
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q35) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q5 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q38 _ _ q5
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q39 q36) :); have q44 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q42 q43 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q44 :) :);
                         (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q45 :)
                       have q48 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q26 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q49 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                       have q50 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q48 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q49)
                       have q51 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q26 q49
                       have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q4))
                       have q53 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q4.t
                       have q54 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q53 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q26 q26 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q27))
                       have q55 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q52 q54
                       have q56 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q55 (Param.r_eq q4)
                       have q57 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q51 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q56)
                       have q58 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q47 q50 q57
                       have q59 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) q31 q58
                       let q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q2
                       let q65 := Real.log q64
                       let q67 := Real.log q2
                       let q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q5
                       let q69 := q68 ^ 90
                       let q70 := Real.log q69⁻¹
                       let q75 := Real.log q26
                       let q87 := Real.log q69
                       let q89 := Real.log q68
                       have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 q89
                       let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q87
                       have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q92
                       let q95 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q70
                       let q96 := q95 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                       have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q96 _ q94
                       let q98 := Real.log q34
                       let q99 := OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 q98
                       let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 q75
                       let q101 := q99 + q100
                       let q102 := q101 + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                       have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q97
                       let q104 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q65
                       let q105 := q104 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                       let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q67
                       let q107 := Real.log q5
                       let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 q107
                       let q109 := q106 + (q108 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
                       let q110 := q105 + q109
                       let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000 (Real.log 1)) + q110
                       have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q103
                       let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q89
                       let q114 := q113 + q93
                       let q115 := OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 q89 + q93
                       have q116 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 90 (q111 + (q114 + q96 + q102)) (q111 + (q115 + q96 + q102)) q89 q112
                       have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q114 _ q96 q87 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q93 _ q113 q87
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q87)))
                       have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q117
                       have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q70
                       have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q120
                       have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q113 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q87) _ q121
                       have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q122
                       have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q123
                       have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q87
                       have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q113 _ q125
                       let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q70
                       let q128 := q127 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                       have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q128 _ q126
                       have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q129
                       have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q130
                       have q132 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q131
                       have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                       have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q135
                       have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000 (Real.log 1)) _ q136
                       have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q137
                       let q139 := q114 + q128
                       let q140 := q139 + q102
                       have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q140 _ q138
                       let q142 := OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000 (Real.log 1)) + q110
                       let q143 := q142 + q140
                       have q144 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q143 (q111 + q140) 1 q141
                       have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1843200000 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                       have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1) _ q145
                       have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000 (Real.log 1)) _ q146
                       have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q147
                       have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q140 _ q148
                       have q150 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 1 q143
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3686400000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000 (Real.log 1)) + q110 + q140)
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q149
                       have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1843200000 1843200000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                       have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q152
                       have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q153
                       have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q154
                       have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q142 _ q155
                       have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3706880000 3686400000 (Real.log 1)
                       have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q160
                       have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q161
                       have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q162
                       let q164 := q139 + (q101 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
                       have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q163
                       have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7393280000 (Real.log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q105 q109 _
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 _)))
                       have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q167
                       have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7393280000 20480000 (Real.log 1)
                       have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479761160000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q169
                       have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q170
                       let q172 := q104 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                       let q173 := q172 + q109
                       have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q173 _ q171
                       have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q174
                       have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000 20480000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7413760000 (Real.log 1)) _ q176
                       have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q177
                       have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q173 _ q178
                       have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q179
                       have q181 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q180
                       have q182 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q175 q181
                       have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                       have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q185
                       have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q186
                       have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q187
                       have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q188
                       let q190 := OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7413760000 (Real.log 1)) + q173
                       have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q190 _ q189
                       let q192 := q139 + (q101 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
                       have q193 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 1 (q190 + q192) (q190 + (q139 + (q101 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q191
                       have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
                       have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q194
                       have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q195
                       have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q196
                       have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q197
                       have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q190 _ q198
                       have q200 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q193 q199
                       have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1843200000 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                       have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q201
                       have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q202
                       have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q172 _ q203
                       have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 7413760000 (Real.log 1))) _ q204
                       have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q192 _ q205
                       have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000 3686400000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q208
                       have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q209
                       let q211 := q108 + OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                       let q212 := q106 + q211
                       let q213 := q172 + q212
                       have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q210
                       have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q192 _ q214
                       let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q213
                       have q217 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 2 (q216 + q192)
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q213 + q192) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q215
                       have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5570560000 1843200000 (Real.log 1)
                       have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059479740680000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q218
                       have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q219
                       have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q220
                       have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q192 _ q221
                       have q223 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q217 q222
                       have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q194
                       have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q224
                       have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q225
                       have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q226
                       have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q227
                       have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q65
                       have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ q230
                       have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ q231
                       have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1))) _ q232
                       let q234 := q101 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                       let q235 := q139 + q234
                       have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ q233
                       have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                       let q238 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q65
                       have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q238 _ q237
                       have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ q239
                       have q241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1))) _ q240
                       have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ q241
                       have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q67
                       have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q243
                       let q245 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q67
                       let q246 := q238 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
                       have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q212 (q245 + q211) q246 q67 q244
                       have q248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1))) _ q247
                       have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ q248
                       have q250 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q242 q249
                       let q256 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q107
                       have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q256 _ q201
                       have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q245 _ q257
                       have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ q258
                       have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1))) _ q259
                       have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ q260
                       have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 q107
                       have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q262
                       have q264 := OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 (q256 + OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) q211 q245 q107 q263
                       have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ q264
                       have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1))) _ q265
                       have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ q266
                       have q268 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q261 q267
                       have q269 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q5
                       let q273 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q75
                       have q274 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q99 + q273 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ q128 q115 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q127 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 _)))
                       let q275 := q256 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                       let q276 := q246 + (q245 + q275)
                       let q277 := OAI.NumberTheory.HeckeWeil.Money.scale 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q276
                       have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q274
                       have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 q75
                       have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q279
                       have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q280
                       have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q115 + q128) _ q281
                       have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q282
                       have q284 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q278 q283
                       have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1843200000 1843200000 q98
                       have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q273 _ q285
                       have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q286
                       let q288 := q115 + (q127 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
                       have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q287
                       have q290 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q289
                       have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 127752192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1
                       have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q294
                       have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q295
                       have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q296
                       let q298 := OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 q98
                       let q299 := q298 + q273
                       let q300 := q288 + (q299 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
                       have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q297
                       let q302 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q276 + q300
                       have q303 := OAI.NumberTheory.HeckeWeil.Money.payScale 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005947607476 6931 q302 (q277 + q300) 1 q301
                       have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476054280000 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q304
                       have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q305
                       have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q306
                       have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q307
                       let q309 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118952129040000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q276 + q300
                       have q310 := OAI.NumberTheory.HeckeWeil.Money.payScale 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005947607476 10000 q302 q309 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q308
                       have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059484634210000 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059467494830000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q312
                       have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q313
                       have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q314
                       have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q315
                       let q317 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059484634210000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q276 + q300
                       have q318 := OAI.NumberTheory.HeckeWeil.Money.payScale 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005946749483 10000 q317 q309 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q316
                       have q319 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1
                       have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q319
                       have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059484634210000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q320
                       have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q321
                       have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q322
                       let q324 := OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059484634210000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q276 + q300
                       have q325 := OAI.NumberTheory.HeckeWeil.Money.payScale 18432000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005946749483 6932 q317 q324 1 q323
                       have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000 8559450000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) _ q327
                       have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q328
                       have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q329
                       have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q330
                       let q332 := OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q276
                       let q333 := q332 + q300
                       have q334 := OAI.NumberTheory.HeckeWeil.Money.payScale 450000 19021 q333 q324 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q331
                       have q335 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q185
                       have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q335
                       have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q299 _ q336
                       have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q337
                       have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q332 _ q338
                       have q340 := OAI.NumberTheory.HeckeWeil.Money.payScale 450000 4096 q333 (q332 + (q288 + (q299 + (OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q339
                       have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q279
                       have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q345
                       have q347 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q346
                       have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q332 _ q347
                       have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q246 q67
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q106 q245 q275 q67 q243))
                       let q351 := q298 + q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                       have q352 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q288 + q351) _ q350
                       let q353 := q106 + q275
                       let q354 := q246 + q353
                       have q355 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5570560000 (Real.log 1)) + q354) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q288 _ q351 q70
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q115 q70 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q127 q95 _ q70 q120)))
                       have q358 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5550080000 20480000 (Real.log 1)
                       have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q358
                       have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q359
                       have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ q360
                       let q362 := q115 + (q95 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
                       let q363 := q362 + q351
                       have q364 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q361
                       have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ q230
                       have q366 := OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q246 q105 q353 q65 q365
                       have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5550080000 (Real.log 1))) _ q366
                       have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q367
                       have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q285
                       have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q370
                       have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q362 _ q371
                       have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5550080000 (Real.log 1)) + (q105 + q353)) _ q372
                       have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q105 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 q275 _ q106 q107 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1843200000 q256 q108 _ q107 q262))
                       have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5550080000 (Real.log 1))) _ q374
                       let q376 := q362 + q102
                       have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q375
                       have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3706880000 1843200000 (Real.log 1)
                       have q380 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q379
                       have q381 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q380
                       have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q381
                       have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q382
                       have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000 3686400000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3706880000 (Real.log 1)) _ q384
                       have q386 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q385
                       have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q386
                       have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q387
                       have q389 := OAI.NumberTheory.HeckeWeil.Money.payScale 1843200000 2
                         (OAI.NumberTheory.HeckeWeil.Money.scale 127770624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041222867416156 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1843200000
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059476074760000
                         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3706880000 (Real.log 1)) + q110 + q376) (q111 + q376) (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q388
                       have q390 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ q96 q115 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q95 _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1843200000 _)))
                       have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q390
                       have q392 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q389 q391
                       have q393 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q394 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q393 2
                       have q402 := fun (q395 : 0 ≤ q34) (q396 : 0 < q26) => have q400 := (fun (q397 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 0) =>
                         have q398 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulMP _ _ q397 q396 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q398 q395 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q400 :)
                       have q414 := fun (q60 : q33 = q34 → 0 < q5 → q5 ≤ q33 → 0 < q34) (q61 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → 0 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q62 : q34 ≤ q5) (q63 : Real.log 1 ≤ q65) (q66 : q67 ≤ q70) (q71 : q65 = Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + q67) (q72 : q5 ≤ q33)
                         (q73 : q33 = q34) (q74 : Real.log (Real.exp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q75)
                         (q76 : 0 < q26) (q77 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q78 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q79 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) (q80 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (q81 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q82 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q83 : Real.log 1 = 0) (q84 : Real.log (Real.exp
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                         (q85 : OAI.NumberTheory.HeckeWeil.Money.scale 1
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                         (q86 : q70 = -q87) (q88 : q87 = OAI.NumberTheory.HeckeWeil.Money.scale 90 q89) (q90 : @LT.lt ℝ _ 0 1) => have q119 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q116 q118
                         (@OAI.NumberTheory.HeckeWeil.Money.flipEq q87 _ q88) :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q124 q132 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q70 _ q86) :);
                         have q134 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q119 q133 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q150 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q85) :);
                         have q157 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q149 q156 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q84) :); have q158 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q151 q157 :);
                         have q159 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q134 q158 :); have q166 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 3686400000 _) q165
                         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q83) :); have q183 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q168 q182 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q80) :);
                         have q184 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q166 q183 :); have q207 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q200 q206 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q79) :);
                         have q229 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q223 q228 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q78) :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q250
                         (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q65 _ q71) :); have q252 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q229 q251 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q207 q252 :);
                         have q254 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q184 q253 :); have q255 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q159 q254 :);
                         have q311 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q303 q310 q82 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q318 q325 q81 :);
                         have q341 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q334 q340 q77 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q326 q341 :);
                         have q343 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q311 q342 :); have q349 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q332 _
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q288 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 _ _ q299 _ q153))) q348 q74 :);
                         have q356 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q352 q355 q66 :); have q357 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q349 q356 :);
                         have q369 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q364 q368 q63 :); have q412 := (fun (q91 : 0 < q5) => have q270 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q269 q91 :);
                         have q271 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q270 :); have q272 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q268 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1843200000 q235 _ _ q89
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1843200000 q139 _ q234 q89 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1843200000 q114 q115 q128 q89 q94))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q271) :);
                         have q291 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q60 q73 q91 q72) :); have q292 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q284 q290 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q291) :);
                         have q293 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q272 q292 :); have q344 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q293 q343 :);
                         have q378 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q377 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q34 q98 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q34) _ q5 q107
                         (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) (q60 q73 q91 q72) q62) :); have q403 := (OAI.NumberTheory.HeckeWeil.Money.relax _ _ (q60 q73 q91 q72) :);
                         have q404 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q402 q403 q76 :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _
                         (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q394 q90 (q61 q82 q404) :);
                         have q406 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q383 q392 q405 :); have q407 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q378 q406 :);
                         have q408 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q369 q407 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q357 q408 :);
                         have q410 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q344 q409 :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q255 q410 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q411 :) :);
                         (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q412 :)
                       have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q34) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q33)
                       have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q420
                       have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q33) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q34)
                       have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q422
                       have q430 := fun (q415 : q33 = q34) (q416 : 0 < q5) (q417 : q5 ≤ q33) => have q419 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q415 :);
                         have q424 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q421 q423 q419 :); have q425 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q424 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q5
                         (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q38 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q416) :); have q428 := (fun (q418 : q34 ≤ 0) =>
                         have q426 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q34 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q34 q422)
                         (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q418) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q5 q33 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q38 _ _ q5
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q421 q417) :); have q427 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q425 q426 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q427 :) :);
                         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q428 :)
                       have q431 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q430
                       have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
                       have q437 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q436
                       have q443 := fun (q432 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q433 : 0 ≤ Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q435 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 _))) q432 :); have q441 := (fun (q434 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q438 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 27724 _))) q437 q434 :); have q439 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q438
                         (@OAI.NumberTheory.HeckeWeil.Money.payLe 17724 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 17724 _)) q433) :); have q440 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q435 q439 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q440 :) :);
                         (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q441 :)
                       have q444 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q443
                       have q445 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q64
                       let q447 := -q64
                       let q449 := 1 + q447
                       have q452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q64)
                       let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q447
                       let q454 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q449
                       let q455 := q453 + q454
                       have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q455 _ q452
                       have q457 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q456
                       let q459 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q64
                       have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
                       have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q455 _ q460
                       have q462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q459) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q453 _ q454 q447
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q447))
                       have q463 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q461 q462
                       let q466 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q459
                       have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q466 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q454 _ q453 q449 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q449))
                       have q468 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q466 + q455)
                       have q474 := fun (q446 : q447 = q447) (q448 : q449 = q449) (q450 : q449 ≤ 0) => have q458 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q457 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q455 _ _ q447
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q453 _ q454 q447 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q447))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q446) :);
                         have q464 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q463 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q455 _ _ q449 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q454 _ q453 q449
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q449))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q448) :); have q465 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q458 q464 :);
                         have q469 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q467 q468 q450 :); have q472 := (fun (q451 : q64 < 1) => have q470 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q469
                         (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q64 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q466 q455 q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q459 _ q64
                         (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q64))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q455 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1))) q451) :); have q471 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q465 q470 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q471 :) :);
                         (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q472 :)
                       have q475 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q447
                       have q476 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q449
                       have q477 := OAI.NumberTheory.HeckeWeil.Money.Translate.rsub 1 (q2 / 2)
                       have q478 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q2 2
                       have q479 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                       have q480 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q479
                       have q481 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
                       have q482 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q480 q481
                       have q483 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q482
                       have q484 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                       have q485 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q483 q484
                       have q486 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q478 q485
                       have q487 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q486
                       have q488 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q487
                       have q489 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q477 q488
                       have q490 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q489
                       have q497 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 1 q2
                       have q502 := fun (q495 : 0 < q64) => have q500 := (fun (q496 : q2 ≤ 0) => have q498 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q497 q496 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q498 q495 :) :);
                         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q500 :)
                       have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q64)
                       let q510 := q454 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       let q511 := q453 + q510
                       have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q509
                       have q513 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q512
                       have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q447
                       have q515 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q510 _ q514
                       let q516 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q459
                       have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q516 _ q515
                       have q519 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q516 q511 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q459 _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 _))) q517
                       have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q449
                       have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q520
                       have q522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q453 _ q521
                       have q523 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q459) _ q522
                       have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q528 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ q527
                       have q529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q453 _ q528
                       have q530 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q466 _ q529
                       let q531 := q466 + q511
                       have q532 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q531 (q466 + (q453 + (q454 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q530
                       have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 1
                       have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ q534
                       have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q535
                       have q537 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q531 (q516 + q511) 1 q536
                       have q544 := fun (q503 : q447 = q447) (q504 : q449 = q449) (q505 : q449 ≤ 0) (q506 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q507 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q518 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q513 q517
                         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q503) :); have q524 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q519 q523 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q504) :);
                         have q525 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q524 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q449 _ q523 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q505) :);
                         have q526 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q518 q525 :); have q533 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 _ _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q466 _ q511 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q459 _ q436))) q532 q506 :);
                         have q538 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q532 q537 q507 :); have q542 := (fun (q508 : q64 ≤ 0) => have q539 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q538
                         (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q64 _ q512 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q508) :); have q540 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q533 q539 :);
                         have q541 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q526 q540 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q541 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q542 :)
                       have q547 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (ParamV.L A.u ^ 90)
                       have q548 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 90
                       have q549 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 89
                       have q550 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q68 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)) q549
                       have q551 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q68 89
                       have q552 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q550 q551
                       have q553 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 90)))) _ q548 q552
                       have q554 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q553
                       have q555 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q554
                       have q556 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q555 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                       have q557 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q547 q556
                       have q558 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q557
                       have q559 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q558 (@And.right _ _ (@defect_bounds X A l))
                       have q562 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                       have q563 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
                       have q564 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
                       have q565 := OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 1
                       have q566 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                       have q567 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q68 90
                       have q570 := fun (q1 : ¬0 < 1 - q2 / 2) => have q491 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q490 q1 :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q491 :);
                         have q493 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q474 q475 q476 q492 :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                         (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q445 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q493 :);
                         have q545 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q544 q475 q476 q492 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper :);
                         have q546 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q502 q545 :); have q560 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q546 q559 :);
                         have q561 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q545 :); have q568 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q414 q431 q444 q58 q494 q560 q561 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _
                         (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q51 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q56)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q56)) q50 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q26
                         (@Real.exp_pos _) q29) q30 q562 q563 q564 q565 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q566
                         (Real.log_inv q69) q567 OAI.NumberTheory.HeckeWeil.Money.DB.onePos :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q59 q568 :)
                       exact Classical.byContradiction q570) : 0 < 1 - A.defect l / 2)]
  nlinarith only [A.defect_pos l, show A.defect l ≤ 1 by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := A.u.base
                                                          let q3 := Real.log (Nat.cast (Param.r q2))
                                                          have q13 := fun (q4 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (q5 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                            have q7 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q4 :);
                                                            have q8 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69310000 _)))
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q5 :); have q11 := (fun (q6 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                            have q9 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 138630000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q6) q8 :);
                                                            have q10 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q7 q9 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q10 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q11 :)
                                                          have q14 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q13 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                          have q15 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                                          have q16 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                                          have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                          have q18 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                                          have q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                          have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q16 q19
                                                          have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                          have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q15 q21
                                                          have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q22
                                                          let q24 : ℝ := Nat.cast q2.t
                                                          have q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q24
                                                          have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q23 q25
                                                          have q27 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q26 (Param.t_big q2)
                                                          have q28 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q27
                                                          have q29 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q14 q28
                                                          let q31 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q24)
                                                          let q32 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q24
                                                          have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q31) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q32)
                                                          let q36 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q3
                                                          have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q35
                                                          have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q32) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31)
                                                          have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q38
                                                          have q45 := fun (q30 : q31 = q32) (q33 : q31 ≤ q3) => have q40 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q39 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q30) :);
                                                            have q43 := (fun (q34 : q3 < q32) => have q41 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q31 q3 q39
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q36 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q33) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q3 q32
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q36 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q37 q34) :);
                                                            have q42 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q40 q41 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q42 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q43 :)
                                                          have q46 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q24 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q47 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                          have q48 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q46 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q47)
                                                          have q49 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q24 q47
                                                          have q50 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q2))
                                                          have q51 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q2.t
                                                          have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q51 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q24 q24 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q25))
                                                          have q53 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q50 q52
                                                          have q54 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q53 (Param.r_eq q2)
                                                          have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q49 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q54)
                                                          have q56 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q45 q48 q55
                                                          have q57 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q29 q56
                                                          let q64 := Real.log (defect A l)
                                                          let q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                          let q66 := q65 ^ 90
                                                          let q67 := Real.log q66⁻¹
                                                          let q69 := Real.log q24
                                                          let q81 := Real.log q66
                                                          let q83 := Real.log q65
                                                          have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 q83
                                                          have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q86
                                                          let q88 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q64
                                                          let q89 := Real.log q3
                                                          let q90 := q88 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 q89
                                                          have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q87
                                                          have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1))) _ q91
                                                          let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q81
                                                          let q94 := q93 + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q67
                                                          let q95 := Real.log q32
                                                          let q96 := OAI.NumberTheory.HeckeWeil.Money.scale 368640000 q95
                                                          let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q96
                                                          let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 368640000 q69
                                                          let q99 := q98 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (Real.exp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
                                                          let q100 := q94 + q97 + q99
                                                          have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q92
                                                          let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q83
                                                          let q103 := q90 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q102)
                                                          let q104 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1)) + q103
                                                          let q105 := OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 q83
                                                          let q106 := q90 + q105
                                                          let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1)) + q106
                                                          have q108 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000 90 (q104 + q100) (q107 + q100) q83 q101
                                                          have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q94 _ q97 q81
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q93 _ _ q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q81)))
                                                          have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q109
                                                          have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000 q67
                                                          have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 q81) _ q112
                                                          have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q97 _ q113
                                                          have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ q114
                                                          have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q115
                                                          have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q81
                                                          let q118 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q67
                                                          have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q117
                                                          have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q97 _ q119
                                                          have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ q120
                                                          have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q121
                                                          have q123 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q122
                                                          have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                          have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q126
                                                          have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1)) _ q127
                                                          have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q128
                                                          let q130 := q93 + q118
                                                          let q131 := q130 + q97
                                                          let q132 := q131 + q99
                                                          have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q129
                                                          let q134 := OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1)) + q103
                                                          let q135 := q134 + q132
                                                          have q136 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q135
                                                            (q104 + q132) 1 q133
                                                          have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1) _ q137
                                                          have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1)) _ q138
                                                          have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q139
                                                          have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q140
                                                          have q142 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 1 q135
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 737280000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1)) + q103 + q132)
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q141
                                                          have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (Real.log (Real.exp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ q144
                                                          have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q145
                                                          have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q146
                                                          have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q147
                                                          have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 741376000 741376000 (Real.log 1)
                                                          have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q152
                                                          have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q153
                                                          have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q154
                                                          let q156 := q98 + OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q131 + (q156 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q155
                                                          have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                                                          have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q159
                                                          have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q160
                                                          have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q161
                                                          let q163 := OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1482752000 (Real.log 1)) + q103
                                                          have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q163 _ q162
                                                          let q165 := q131 + (q156 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                                                          have q166 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 1 (q163 + q165) (q163 + (q131 + (q156 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q164
                                                          have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
                                                          have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q167
                                                          have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q168
                                                          have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q169
                                                          have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q163 _ q170
                                                          have q172 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q166 q171
                                                          have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                          have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q173
                                                          have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q174
                                                          have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1482752000 (Real.log 1))) _ q175
                                                          have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q165 _ q176
                                                          have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 737280000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) _ q180
                                                          have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q181
                                                          let q183 := OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q102
                                                          let q184 := q90 + q183
                                                          have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q184 _ q182
                                                          have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q165 _ q185
                                                          let q187 := OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) + q184
                                                          have q188 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2 (q187 + q165)
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) + q184 + q165) (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q186
                                                          have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1114112000 368640000 (Real.log 1)
                                                          have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q189
                                                          have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q190
                                                          have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q184 _ q191
                                                          have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q165 _ q192
                                                          have q194 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q188 q193
                                                          have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q167
                                                          have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q195
                                                          have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q196
                                                          have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ q197
                                                          have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 q89
                                                          have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q200
                                                          have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q183 _ q201
                                                          have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1))) _ q202
                                                          let q204 := q131 + (q156 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                                                          have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q204 _ q203
                                                          have q206 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ q183 _ _ q174))) q205
                                                          have q207 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q3
                                                          let q214 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q69 + OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          let q215 := q214 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
                                                          have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q215 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ q97 q130 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ q96 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 _)))
                                                          let q217 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q89
                                                          let q218 := q88 + q217 + q105
                                                          let q219 := OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) + q218
                                                          have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q216
                                                          have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 q69
                                                          have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q221
                                                          have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q222
                                                          have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q223
                                                          have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q224
                                                          have q226 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q220 q225
                                                          have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 q95
                                                          have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q227
                                                          have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q228
                                                          have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q215 _ q229
                                                          have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q230
                                                          have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1
                                                          have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q234
                                                          have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) _ q235
                                                          have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q236
                                                          let q238 := q130 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 737280000 q95)
                                                          let q239 := q238 + q215
                                                          have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q237
                                                          let q241 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) + q218 + q239
                                                          have q242 := OAI.NumberTheory.HeckeWeil.Money.payScale 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186682148 6931 q241
                                                            (q219 + q239) 1 q240
                                                          have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) _ q243
                                                          have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q244
                                                          have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q245
                                                          have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q246
                                                          let q248 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 73728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023733642960000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) + q218 + q239
                                                          have q249 := OAI.NumberTheory.HeckeWeil.Money.payScale 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186682148 10000 q241 q248
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q247
                                                          have q252 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011868533370000 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011865109590000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) _ q252
                                                          have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q253
                                                          have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q254
                                                          have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q255
                                                          let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011868533370000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) + q218 + q239
                                                          have q258 := OAI.NumberTheory.HeckeWeil.Money.payScale 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186510959 10000 q257 q248
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q256
                                                          have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1
                                                          have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q259
                                                          have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011868533370000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) _ q260
                                                          have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q261
                                                          have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q262
                                                          let q264 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011868533370000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) + q218 + q239
                                                          have q265 := OAI.NumberTheory.HeckeWeil.Money.payScale 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186510959 6932 q257 q264 1 q263
                                                          have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 1711890000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) _ q267
                                                          have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q268
                                                          have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q269
                                                          have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q270
                                                          let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1114112000 (Real.log 1)) + q218
                                                          let q273 := q272 + q239
                                                          have q274 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 19021 q273 q264 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q271
                                                          have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q272 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q215 _ q238 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q214 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ _ _ q159)))
                                                          let q276 := q238 + (q214 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                                                          have q277 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 4096 q273 (q272 + q276) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q275
                                                          have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1110016000 4096000 (Real.log 1)
                                                          have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q281
                                                          have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q282
                                                          have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q283
                                                          have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q284
                                                          have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1110016000 (Real.log 1))) _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 _ _ q105 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q88 _ q217 q64
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q64)))
                                                          have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q286
                                                          have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q69) _ q144
                                                          have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q289
                                                          have q291 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q238 _ q290
                                                          let q292 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1110016000
                                                            (Real.log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 q64 + q217 + q105)
                                                          have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q291
                                                          have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ q99 q238 q69
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ _ q69 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ q98 _ q69 q221)))
                                                          let q297 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1110016000 (Real.log 1)) + q218
                                                          have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q297 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q238 _ q99 q67
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q130 q94 _ q67 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 q118 _ q93 q67 q112)))
                                                          have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 741376000 368640000 (Real.log 1)
                                                          have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q301
                                                          have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q302
                                                          have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q106 _ q303
                                                          let q305 := q94 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q96) + q99
                                                          have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q305 _ q304
                                                          have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1)) _ q180
                                                          have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q307
                                                          have q309 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q106 _ q308
                                                          have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q305 _ q309
                                                          have q311 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2
                                                            (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
                                                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 741376000 (Real.log 1)) + q106 + q305) (q107 + q305) (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q310
                                                          have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ q97 q94 _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ q96 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 _)))
                                                          have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q312
                                                          have q314 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q311 q313
                                                          have q315 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q316 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q315 2
                                                          have q324 := fun (q317 : 0 ≤ q32) (q318 : 0 < q24) => have q322 := (fun (q319 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 0) =>
                                                            have q320 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulMP _ _ q319 q318 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q320 q317 :) :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q322 :)
                                                          have q336 := fun (q58 : q31 = q32 → 0 < q3 → q3 ≤ q31 → 0 < q32) (q59 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → 0 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q60 : q32 ≤ q3) (q61 : q3 ≤ q31) (q62 : q31 = q32) (q63 : q64 ≤ q67) (q68 : Real.log (Real.exp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q69) (q70 : 0 < q24)
                                                            (q71 : Real.log 1 < q64) (q72 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q73 : Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
                                                            (q74 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) (q75 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
                                                            (q76 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (q77 : Real.log 1 = 0) (q78 : Real.log (Real.exp
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                            (q79 : OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                            (q80 : q67 = -q81) (q82 : q81 = OAI.NumberTheory.HeckeWeil.Money.scale 90 q83) (q84 : @LT.lt ℝ _ 0 1) => have q111 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q108 q110
                                                            (@OAI.NumberTheory.HeckeWeil.Money.flipEq q81 _ q82) :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q116 q123
                                                            (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q67 _ q80) :); have q125 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q111 q124 :);
                                                            have q143 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q136 q142 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q79) :);
                                                            have q149 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q148 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q78) :);
                                                            have q150 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q143 q149 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q125 q150 :);
                                                            have q158 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 741376000 _) q157 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q77) :);
                                                            have q178 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q172 q177 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q74) :);
                                                            have q179 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q178 :); have q199 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q194 q198
                                                            (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q73) :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q242 q249 q76 :);
                                                            have q266 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q258 q265 q75 :); have q278 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q274 q277 q72 :);
                                                            have q279 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q266 q278 :); have q288 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q285 q287 q71 :);
                                                            have q295 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q293 q294 q68 :); have q296 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q288 q295 :);
                                                            have q299 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 _ q292 _ q64 q286) q298 q63 :); have q334 := (fun
                                                            (q85 : 0 < q3) => have q208 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q207 q85 :); have q209 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q208 :);
                                                            have q210 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q206 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ q204 q83
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ q83 (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ q105 _ q83 q87)))
                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q209) :); have q211 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q199 q210 :);
                                                            have q212 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q179 q211 :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q151 q212 :);
                                                            have q232 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q58 q62 q85 q61) :); have q233 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q226 q231
                                                            (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q232) :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q233 q250 :);
                                                            have q280 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q251 q279 :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q297 q95 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ q99 q95
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q94 q95 q228))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 q297 _ _ q89
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q218 q106 _ q89 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ q90 q105 q89 q201)))
                                                            (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q32 q95 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q32) _ q3 q89 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3)
                                                            (q58 q62 q85 q61) q60) :); have q325 := (OAI.NumberTheory.HeckeWeil.Money.relax _ _ (q58 q62 q85 q61) :);
                                                            have q326 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q324 q325 q70 :); have q327 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                            (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q316 q84
                                                            (q59 q76 q326) :); have q328 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q306 q314 q327 :); have q329 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q300 q328 :);
                                                            have q330 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q299 q329 :); have q331 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q296 q330 :);
                                                            have q332 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q280 q331 :); have q333 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q213 q332 :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.crash _ q333 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q334 :)
                                                          have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q32) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q31)
                                                          have q343 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q342
                                                          have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q31) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32)
                                                          have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q344
                                                          have q352 := fun (q337 : q31 = q32) (q338 : 0 < q3) (q339 : q3 ≤ q31) => have q341 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q337 :);
                                                            have q346 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q343 q345 q341 :); have q347 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q346
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q36 _ _ q3
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q338) :); have q350 := (fun (q340 : q32 ≤ 0) => have q348 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q32 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q32 q344) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q340)
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q3 q31 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q36 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q343 q339) :);
                                                            have q349 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q347 q348 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q349 :) :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q350 :)
                                                          have q353 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q352
                                                          have q358 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
                                                          have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q358
                                                          have q365 := fun (q354 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (q355 : 0 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q357 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 _))) q354 :); have q363 := (fun (q356 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                                                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q360 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 27724 _))) q359 q356 :); have q361 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q360
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLe 17724 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 17724 _)) q355) :); have q362 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q357 q361 :);
                                                            (OAI.NumberTheory.HeckeWeil.Money.crash _ q362 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q363 :)
                                                          have q366 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q365
                                                          have q367 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                                                          have q369 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (defect A l)
                                                          have q370 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (ParamV.L A.u ^ 90)
                                                          have q371 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 90
                                                          have q372 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 89
                                                          have q373 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q65
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q372
                                                          have q374 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q65 89
                                                          have q375 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q373 q374
                                                          have q376 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 90)))) _ q371 q375
                                                          have q377 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q376
                                                          have q378 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q377
                                                          have q379 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q378 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                          have q380 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q370 q379
                                                          have q381 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q369 q380
                                                          have q382 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q381 (@And.right _ _ (@defect_bounds X A l))
                                                          have q385 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                          have q386 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
                                                          have q387 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
                                                          have q388 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                          have q389 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q65 90
                                                          have q392 := fun (q1 : ¬defect A l ≤ 1) => have q368 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q367 (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1) :);
                                                            have q383 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q368 q382 :);
                                                            have q384 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1) :);
                                                            have q390 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q336 q353 q366 q56 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _
                                                            (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q49 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q54)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q54)) q48 q383
                                                            (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q24
                                                            (@Real.exp_pos _) q27) q28 q384 q385 q386 q387 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q388
                                                            (Real.log_inv q66) q389 OAI.NumberTheory.HeckeWeil.Money.DB.onePos :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q57 q390 :)
                                                          exact Classical.byContradiction q392)]

private lemma lower_choose (h g : ℕ) (hh : 1 ≤ h) :
    (h : ℝ)^g / g.factorial ≤ ((h-1+g).choose g : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  have he := Nat.ascFactorial_eq_factorial_mul_choose (h-1) g
  rw [Nat.sub_add_cancel hh] at he
  exact_mod_cast (he ▸ Nat.pow_succ_le_ascFactorial h g :
    h^g ≤ g.factorial * (h-1+g).choose g)

private lemma dim_aux [NNData] (l : ℕ) :
    ∀ᶠ j in atTop,
      ∀ n ≤ 4^l * (A.J l j + 10 * A.t l j),
        ((n + X.jetSlack + X.g).choose X.g : ℝ) ≤
          (1 + A.defect l) * ((4^l : ℝ)^X.g * ((A.H l j - 1 + X.g).choose X.g : ℝ)) := by
  have hT : (A.T l : ℝ) ≥ 100 := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : ℝ := Nat.cast (T A l)
                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                     let q4 := A.u.base
                                     let q5 := Real.log (Nat.cast (Param.r q4))
                                     let q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q5
                                     let q7 := Real.log q6
                                     have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000000 q7
                                     have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q8
                                     let q10 := Real.log q5
                                     let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 q10
                                     let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 8151040000 (Real.log 1) + q11
                                     have q13 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q9
                                     have q14 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q13
                                     let q15 := q6 ^ 100
                                     let q16 := Real.log q15
                                     let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q16
                                     let q18 : ℝ := Nat.cast q4.t
                                     let q19 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q18
                                     let q20 := Real.log q19
                                     let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 q20
                                     let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q21
                                     let q23 := Real.log q18
                                     let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 q23
                                     let q25 := q24 + OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 (Real.log (Real.exp
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4055040000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
                                     let q26 := q17 + q22 + q25
                                     have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q14
                                     let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
                                     let q29 := q28 + OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                     let q30 := q12 + q29
                                     let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q30
                                     let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 q7
                                     let q33 := q32 + OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                     let q34 := q12 + q33
                                     let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q34
                                     have q36 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 100 (q31 + q26) (q35 + q26) q7 q27
                                     have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q25 q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q17 _ q22 q16
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q16)))
                                     have q38 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q37 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q16 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q6 100))
                                     have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                     have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q39
                                     have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q40
                                     let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q16
                                     let q43 := q42 + q22
                                     let q44 := q43 + q25
                                     have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q41
                                     let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q30
                                     let q47 := q46 + q44
                                     have q48 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q47 (q31 + q44) 1 q45
                                     have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                     have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q49
                                     have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1) _ q50
                                     have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q51
                                     have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q52
                                     have q54 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000000 1 q47
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 8192000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q30 + q44)
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q53
                                     have q55 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q54 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                     have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000 4096000000 (Real.log (Real.exp
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                     have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q56
                                     have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q57
                                     have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q58
                                     have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q59
                                     have q61 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q60 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                     have q62 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q55 q61
                                     have q63 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q38 q62
                                     have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8151040000 q12 _ q29 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8151040000 _ _ q11 _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8151040000 8151040000 _)))
                                     let q65 := q24 + OAI.NumberTheory.HeckeWeil.Money.scale 8192000000 (Real.log (Real.exp
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                     have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q43 + (q65 + (OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q64
                                     have q67 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
                                     have q68 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 8151040000 _) q66 q67
                                     have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                                     have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q69
                                     have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q70
                                     have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q71
                                     let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 16302080000 (Real.log 1) + q11
                                     let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q73 + q29)
                                     have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q72
                                     let q76 := q43 + (q65 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                                     have q77 := OAI.NumberTheory.HeckeWeil.Money.payScale 4055040000 1 (q74 + q76) (q74 + (q43 + (q65 + (OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q75
                                     have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
                                     have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q78
                                     have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q79
                                     have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q80
                                     have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q81
                                     have q83 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q77 q82
                                     have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                     have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q84
                                     have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q73 _ q85
                                     have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q86
                                     have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ q87
                                     have q89 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q83 q88 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                     have q90 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q68 q89
                                     have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000 8110080000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                     have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q91
                                     have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1) _ q92
                                     let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 12247040000 (Real.log 1) + q11
                                     let q95 := q28 + OAI.NumberTheory.HeckeWeil.Money.scale 8151040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                     let q96 := q94 + q95
                                     have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q96 _ q93
                                     have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ q97
                                     let q99 := OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q96
                                     have q100 := OAI.NumberTheory.HeckeWeil.Money.payScale 4055040000 2 (q99 + q76)
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q96 + q76) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q98
                                     have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12247040000 4055040000 (Real.log 1)
                                     have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q101
                                     have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q102
                                     have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight 4055040000 q96 (q73 + q95)
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129975358840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (Real.log 1) q103
                                     have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ q104
                                     have q106 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q100 q105
                                     have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q78
                                     have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q107
                                     have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q108
                                     have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q109
                                     have q111 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q106 q110 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                     let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q23 + OAI.NumberTheory.HeckeWeil.Money.scale 8192000000 (Real.log (Real.exp
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                     let q113 := q112 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
                                     have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000000 _ q22 q42 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000000 _ _ q21 _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000000 _)))
                                     have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q114
                                     have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000000 q23
                                     have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000000 (Real.log (Real.exp
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q116
                                     have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q117
                                     have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q118
                                     have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q119
                                     have q121 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q115 q120
                                     have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000 4096000000 q20
                                     have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q122
                                     have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q123
                                     have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q124
                                     have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q125
                                     have q136 := fun (q127 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                       (q128 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                       have q130 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q127 :); have q131 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q128 :); have q134 := (fun (q129 : Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q132 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q131 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q129) :);
                                       have q133 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q130 q132 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q133 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q134 :)
                                     have q137 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q136 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                     have q138 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                     have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                     have q140 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     have q141 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                     have q142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q141 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                     have q143 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q139 q142
                                     have q144 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q143 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                     have q145 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q138 q144
                                     have q146 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q145
                                     have q147 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q18
                                     have q148 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q146 q147
                                     have q149 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q148 (Param.t_big q4)
                                     have q150 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q149
                                     have q151 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q137 q150
                                     have q152 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q151
                                     have q153 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q126 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q152)
                                     have q154 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q111 q153
                                     have q155 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q90 q154
                                     have q156 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q63 q155
                                     have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4055040000 4096000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                     have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q157
                                     let q159 := OAI.NumberTheory.HeckeWeil.Money.scale 12247040000 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q10
                                     have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ q158
                                     have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q160
                                     let q162 := q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000000 q20)
                                     let q163 := q162 + q113
                                     have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q161
                                     have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000000 q10
                                     have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12247040000 (Real.log 1)) _ q165
                                     have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q166
                                     have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight 4096000000 (q159 + q95) q96
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q10 q167
                                     have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q168
                                     have q170 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q164 q169
                                     have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q8
                                     have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ q171
                                     have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q172
                                     have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q173
                                     let q176 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6
                                     let q177 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q5
                                     let q179 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q18)
                                     let q183 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q179
                                     let q184 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q19 + q183
                                     let q185 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5 + q176 + q184
                                     let q186 := q177 + q176 + q184
                                     have q187 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q185 q186 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q177 q176 q5
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q5)))
                                     let q188 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q6
                                     have q189 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q185 (q188 + q184) q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q184 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q176 _ _ q6
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)))
                                     have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q19
                                     have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q183 _ q191
                                     have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q188 _ q192
                                     have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q179
                                     let q195 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19
                                     have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ q194
                                     have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q188 _ q196
                                     have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
                                     have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q184 _ q201
                                     have q209 := fun (q175 : q176 = q177) (q178 : q179 = q19) (q180 : q179 ≤ q5) (q181 : 0 < q19) => have q190 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q187 q189
                                       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q175) :); have q198 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q193 q197 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q178) :);
                                       have q199 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q190 q198 :); have q200 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q197
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q188 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q177 _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q5))) q180 :); have q207 := (fun
                                       (q182 : q6 ≤ 0) => have q203 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q202 (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q186) q182 :);
                                       have q204 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q184 _ q19 q192) q181) q203 :); have q205 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q200 q204 :);
                                       have q206 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q199 q205 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q206 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q207 :)
                                     have q210 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q5
                                     have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q18 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                     have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                     have q213 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q211 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q212)
                                     have q214 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q18 q212
                                     have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q4))
                                     have q216 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q4.t
                                     have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q216 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q18 q18 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q147))
                                     have q218 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q215 q217
                                     have q219 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q218 (Param.r_eq q4)
                                     have q220 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q214 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q219)
                                     have q221 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q209 q210 q213 q220 q151
                                     have q222 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q221
                                     have q223 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q170 q174 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q222)
                                     have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1
                                     have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q224
                                     let q226 := q32 + OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                     let q227 := q159 + q226
                                     have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _ q225
                                     have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q228
                                     let q230 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q227 + q163
                                     have q231 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012996716684 6931 q230
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283893760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q227 + q163) 1 q229
                                     have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967248760000 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967166840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                     have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q232
                                     have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q233
                                     have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _ q234
                                     have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q235
                                     let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000259934415600000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q227 + q163
                                     have q238 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012996716684 10000 q230 q237 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q236
                                     have q239 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q231 q238 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                                     have q240 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q223 q239
                                     have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129985997630000 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129948417970000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                     have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q241
                                     have q243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q242
                                     have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _ q243
                                     have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q244
                                     let q246 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129985997630000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q227 + q163
                                     have q247 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012994841797 10000 q246 q237 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q245
                                     have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1
                                     have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129985997630000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q248
                                     have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _ q249
                                     have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q250
                                     let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129985997630000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q227 + q163
                                     have q253 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012994841797 6932 q246 q252 1 q251
                                     have q254 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q247 q253 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                     have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967166840000 18830790000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                     have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q255
                                     have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1) _ q256
                                     have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _ q257
                                     have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q258
                                     let q260 := OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967166840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q227
                                     let q261 := q260 + q163
                                     have q262 := OAI.NumberTheory.HeckeWeil.Money.payScale 990000 19021 q261 q252 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q259
                                     have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4055040000 q113 _ q162 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4055040000 _ _ q112 _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4055040000 _ _ _ _ q69)))
                                     have q264 := OAI.NumberTheory.HeckeWeil.Money.payScale 990000 4096 q261 (q260 + (q162 + (q112 + (OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q263
                                     have q265 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                     have q266 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q262 q264 q265
                                     have q267 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q254 q266
                                     have q268 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q240 q267
                                     have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q23) _ q56
                                     have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4055040000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q269
                                     have q271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q162 _ q270
                                     have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ q271
                                     have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000000 _ q25 q162 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000000 _ _ _ q23
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000000 _ q24 _ q23 q116)))
                                     have q274 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q272 q273 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q18 (@Real.exp_pos _) q149)
                                     have q275 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q19
                                     have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q179) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q19)
                                     have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q5) _ q279
                                     have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q179
                                     have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ q281
                                     have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q5) _ q282
                                     have q289 := fun (q276 : q179 = q19) (q277 : q179 ≤ q5) => have q284 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q280 q283 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q276) :);
                                       have q287 := (fun (q278 : q5 < q19) => have q285 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q179 q5 q283
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q277) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q5 q19
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q280 q278) :); have q286 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q284 q285 :);
                                       (OAI.NumberTheory.HeckeWeil.Money.crash _ q286 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q287 :)
                                     have q290 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q289 q213 q220
                                     have q291 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q275 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) q151 q290
                                     have q292 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000000 _ _ q260 q20
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000000 _ q162 q25 q20 q124)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000000 q260 _ _ q10
                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000000 q227 _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000000 q159 q94 q226 q10 q166))) q291
                                     have q293 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q274 q292
                                     have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q16
                                     let q295 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q21
                                     have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q295 _ q294
                                     have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q296
                                     have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967166840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q94 + q226)) _ q297
                                     have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4055040000 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                     have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q299
                                     have q301 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q94 _ q300
                                     have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967166840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q301
                                     let q303 := q17 + q295 + q25
                                     have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ q302
                                     have q305 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q15
                                     have q306 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)
                                     have q307 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q221
                                     have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q15)
                                     have q312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) _ q311
                                     have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q15) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)
                                     have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) _ q313
                                     have q320 := fun (q308 : q15 ≤ q2) (q309 : q2 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) => have q315 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q312 q314 q308 :);
                                       have q318 := (fun (q310 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 < q15) => have q316 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q15
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q15
                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q15 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q15))) q310) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q2 _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q2 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)))
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)) q309) :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q315 q316 :);
                                       (OAI.NumberTheory.HeckeWeil.Money.crash _ q317 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q318 :)
                                     have q321 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 100
                                     have q322 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                                     have q323 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)) q322
                                     have q324 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q6 99
                                     have q325 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q323 q324
                                     have q326 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q321 q325
                                     have q327 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q326 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                     have q328 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q327 (@T_bounds X A l)
                                     have q329 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q322 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                     have q335 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8151040000 4096000000 (Real.log 1)
                                     have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q335
                                     have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ q336
                                     have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight 4096000000 q34 (q94 + q33)
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967166840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (Real.log 1) q337
                                     have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ q338
                                     have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967166840000 8192000000 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                     have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q340
                                     have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1) _ q341
                                     have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ q342
                                     have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ q343
                                     have q345 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000000 2
                                       (OAI.NumberTheory.HeckeWeil.Money.scale 283934720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080243336804 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129967166840000
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q34 + q303) (q35 + q303) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q344
                                     have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                     have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q346
                                     have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q347
                                     have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q348
                                     have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q349
                                     have q351 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q345 q350
                                     have q352 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                     have q353 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q352 2
                                     have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
                                     have q360 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q359
                                     have q366 := fun (q354 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                       (q355 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                       have q357 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q354 :); have q358 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q355 :); have q364 := (fun (q356 : OAI.NumberTheory.HeckeWeil.Money.scale 4
                                       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q361 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q360 q356 :);
                                       have q362 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q358 q361 :); have q363 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q357 q362 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q363 :) :);
                                       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q364 :)
                                     have q367 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q366 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                     have q368 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                                       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q353 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q367
                                     have q369 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q339 q351 q368
                                     have q374 := fun (q1 : ¬q2 ≥ 100) => have q330 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q329 q1 :); have q331 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q330 :);
                                       have q332 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q320 q328 q331 :); have q333 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q305 _ _ _ q306 q307 q332 :);
                                       have q334 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q298 q304 q333 :); have q370 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q334 q369 :);
                                       have q371 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q293 q370 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q268 q371 :);
                                       have q373 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q156 q372 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q373 :)
                                     exact Classical.byContradiction q374)
  have hT' : A.T l ≥ 100 := by exact_mod_cast hT
  filter_upwards [
    (A.tendsto_t l).eventually (eventually_ge_atTop (X.jetSlack + X.g)),
    (A.tendsto_H l).eventually (eventually_ge_atTop 1)] with j hj hj' n hn
  let b := 1 + 24 / (A.T l : ℝ)
  have rnat : n + X.jetSlack + X.g ≤ 4^l * (A.J l j + 11 * A.t l j) := by
    rw [Nat.add_assoc, show 11 * A.t l j = 10 * A.t l j + A.t l j by omega,
      ← Nat.add_assoc (A.J l j), Nat.mul_add]
    exact Nat.add_le_add hn (hj.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have rreal : ((n + X.jetSlack + X.g : ℕ) : ℝ) ≤
      4^l * (b * (A.H l j : ℝ)) := by
    apply le_trans (Nat.cast_le.mpr rnat)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold J H
    push_cast [Nat.cast_sub (show 1 ≤ A.T l by omega),
      Nat.cast_sub (show 2 ≤ A.T l by omega)]
    rw [← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold b
    have hT0 : (A.T l : ℝ) > 0 := by linarith only [hT]
    rw [one_add_div hT0.ne', div_mul_eq_mul_div, le_div_iff₀ hT0]
    nlinarith only [hT]
  apply le_trans (Nat.choose_le_pow_div _ _)
  apply le_trans <| div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) rreal X.g) (by positivity)
  rw [mul_pow, mul_pow, mul_div_assoc, mul_div_assoc, mul_left_comm]
  have hd := A.defect_pos l
  gcongr
  · exact A.amplification l
  · exact lower_choose _ _ hj'

variable [NNData]

lemma card_idx (l j : ℕ) (hh : 1 ≤ A.H l j) :
    Fintype.card (A.idx l j) = X.e * (A.H l j - 1 + X.g).choose X.g := by
  rw [← Nat.card_eq_fintype_card]
  exact Taylor.card_idx_last A.dim_pos X.e_pos hh

private lemma idx_card_bound_aux (l j : ℕ)
    (hh : 1 ≤ A.H l j) :
    (Fintype.card (A.idx l j) : ℝ) ≤ X.e * A.rate l ^ X.g * (j : ℝ)^X.g := by
  have h : (A.H l j : ℝ) ≤ A.rate l * j := by
    rw [mul_comm]
    exact le_trans (Nat.cast_le.mpr <| A.H_le l j) (A.J_le l j)
  rw [A.card_idx l j hh, Nat.cast_mul, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (Nat.cast_le.mpr <| Nat.choose_add_le_add_one_pow _ _)
  rw [Nat.sub_add_cancel hh, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

lemma card_slot (l j : ℕ) :
    Fintype.card (A.Slot l j) = (4 ^ l)^X.g * Fintype.card (A.idx l j) := by
  unfold Slot
  rw [Fintype.card_prod, GridV.card, pow_mul, pow_right_comm 2 l 2, A.dim]
  rfl

lemma card_idx_bound (l : ℕ) :
    ∀ᶠ j in atTop, (Fintype.card (A.idx l j) : ℝ) ≤
      X.e * A.rate l ^ X.g * (j : ℝ)^X.g :=
  ((A.tendsto_H l).eventually (eventually_ge_atTop 1)).mono
    (fun _ h => idx_card_bound_aux A _ _ h)

/-- Log-rank negligible. -/
theorem card_slot_bound (l : ℕ) :
    ∀ᶠ j in atTop, (Fintype.card (A.Slot l j) : ℝ) ≤ Real.exp j := by
  let c : ℝ := (4 ^ l)^X.g * (X.e * A.rate l ^ X.g)
  have ht : ∀ᶠ j : ℕ in atTop, c ≤ Real.exp j / (j : ℝ)^X.g :=
    ((Real.tendsto_exp_div_pow_atTop X.g).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop c)
  filter_upwards [A.card_idx_bound l, eventually_gt_atTop 0, ht] with j hj hj0 he
  rw [card_slot, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [← mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp he

/-- Relative dimension estimate. Allows modest degree enlargement. -/
theorem dimension_bound [NNTheory] (l : ℕ) :
    ∀ᶠ j in atTop,
      ∀ n ≤ 4^l * (A.J l j + 10 * A.t l j),
        (Module.finrank ℂ (X.forms n) : ℝ) ≤
          (1 + A.defect l) * Fintype.card (A.Slot l j) := by
  filter_upwards [dim_aux A l,
    (A.tendsto_H l).eventually (eventually_ge_atTop 1)] with j hj hj' n hn
  apply le_trans (Nat.cast_le.mpr <| X.hilbert_upper n)
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (hj n hn) (by positivity))
  rw [card_slot, A.card_idx l j hj']
  push_cast
  exact le_of_eq (by ring)

end DynData
end SAV.MX
