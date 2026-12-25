-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Coin
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Permutation discrepancy

For each desired cut we price its discrepancy exponentially, and choose a minimizer
of the total potential. Bounding changes when swapping two positions certifies
simultaneous upper bounds on discrepancies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I K : Type}

open Real

/-- Discrepancy between the intersection of two sets and the independent prediction.
We want simultaneous upper bounds for some number of cuts `(x,z)` and one mixer `σ`. -/
def gap (x z : I → Prop) (σ : Equiv.Perm I) : ℝ :=
  pop (fun i => x (σ i) ∧ z i) - (pop x : ℝ) * pop z / Nat.card I

private def ind (b : Prop) : ℝ := if b then 1 else 0

private lemma pop_ind [Fintype I] (x : I → Prop) :
    (pop x : ℝ) = ∑ i, ind (x i) := by
  rw [pop_eq]; simp [ind]

private lemma gap_sum [Fintype I] (x z : I → Prop) (σ : Equiv.Perm I) :
    gap x z σ = (∑ i, ind (x (σ i)) * ind (z i)) -
      (pop x : ℝ) * pop z / Nat.card I := by
  rw [gap, pop_ind]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : z i <;> simp [h, ind]

section Swap
variable (x z : I → Prop) (σ : Equiv.Perm I)

private lemma inc [Finite I] (i j : I) :
    gap x z ((Equiv.swap i j).trans σ) - gap x z σ =
      (ind (x (σ j)) - ind (x (σ i))) * (ind (z i) - ind (z j)) := by
  let := Fintype.ofFinite I
  rw [gap_sum, gap_sum, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, ((if i = k then (ind (x (σ j)) - ind (x (σ i))) * ind (z i) else 0) -
               if j = k then (ind (x (σ j)) - ind (x (σ i))) * ind (z j) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Equiv.trans_apply]
      split_ifs with hi hj hj
      · subst i; subst j; simp
      · subst i; rw [Equiv.swap_apply_left]; ring
      · subst j; rw [Equiv.swap_apply_right]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]; simp
    _ = _ := by rw [Finset.sum_sub_distrib]; simp; ring

variable [Fintype I]

/-- Mean-reverting discrepancy under a random swap (ordered pair including diagonal). -/
private lemma drift [Nonempty I] :
    ∑ i, ∑ j, (gap x z ((Equiv.swap i j).trans σ) - gap x z σ) =
      -(2 * (Nat.card I : ℝ)) * gap x z σ := by
  simp_rw [inc, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [gap_sum, pop_ind, pop_ind, ← Equiv.sum_comp σ (fun i => ind (x i))]
  simp only [Finset.sum_const]
  simp only [nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]
  have : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp
  ring

private lemma delta {t D D' : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hi : |D' - D| ≤ 1) :
    exp (t * D') - exp (t * D) ≤ exp (t * D) * (t * (D' - D) + t ^ 2) := by
  have h1 := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := t * (D' - D)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := D' + -D
                                                                            let q3 := q2 * t
                                                                            let q4 := log q3
                                                                            have q5 := Money.payLeft _ _ _ (Money.scale 1 q4) _ (Money.payLeaf 1 1 (log 1))
                                                                            let q6 := log q2
                                                                            let q7 := Money.scale 1 q6 + Money.scale 1 (log t)
                                                                            have q8 := Money.payZero 1 (Money.scale 1 (log 1) + Money.scale 1 q4 + q7)
                                                                            have q9 := Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q7 _ q5) q8 (Money.weakenEq _ _ log_one)
                                                                            have q10 := Money.payLeft _ _ _ (Money.scale 1 (log t)) _ (Money.payLeaf 1 1 q6)
                                                                            let q11 := Money.scale 1 (log 1) + Money.scale 0 q4
                                                                            have q12 := Money.payRight _ _ _ (Money.scale 2 q6) _ (Money.payLeaf 1 1 (log t))
                                                                            have q13 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q11 _ q10) (Money.payRight _ _ _ q11 _ q12)
                                                                            let q15 := |q3|
                                                                            let q16 := -q3
                                                                            have q21 := Money.payRight _ _ _ (Money.scale 6932 1) _ (Money.payLeaf 0 1 q3)
                                                                            let q22 := Money.scale 0 q15 + Money.scale 10000 (log (Money.NormLemma.qp 1 0))
                                                                            have q23 := Money.payNeg _ _ _ _ (Money.payLeft _ _ _ q22 _ q21)
                                                                            let q25 := Money.scale 0 q3
                                                                            have q26 := Money.payLeft _ _ _ q25 _ (Money.payLeaf 6931 1 1)
                                                                            have q27 := Money.payLeft _ _ _ (Money.scale 10000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 0 1 q15)
                                                                            let q28 := Money.scale 6931 1 + q25
                                                                            let q30 := Money.scale 0 1 + q25
                                                                            let q31 := Money.scale 1 q15
                                                                            let q32 := q31 + Money.scale 10000 (log (Money.NormLemma.qp 1 0))
                                                                            let q33 := q30 + q32
                                                                            have q34 := Money.payScale 1 6931 q33 (q28 + q32) 1 (@Money.payLeft 6931 _ q28 _ _ (@Money.payLeft 6931 _ _ q25 _ (@Money.payLeaf 0 6931 _)))
                                                                            have q35 := Money.payScale 1 10000 q33 (q30 + (q31 + Money.scale 20000 (log (Money.NormLemma.qp 1 0)))) (log (Money.NormLemma.qp 1 0))
                                                                              (@Money.payRight 10000 q32 _ q30 _ (@Money.payRight 10000 _ _ q31 _ (@Money.payLeaf 10000 10000 _)))
                                                                            have q36 := Money.payScale 1 6932 q33 (Money.scale 6932 1 + q25 + q32) 1 (@Money.payLeft 6932 q30 _ q32 _ (@Money.payLeft 6932 _ _ q25 _ (@Money.payLeaf 0 6932 _)))
                                                                            have q41 := fun (q14 : q15 = q16) (q17 : Money.scale 10000 (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1) (q18 : Money.scale 6931 1 < Money.scale 10000 (log
                                                                              (Money.NormLemma.qp 1 0))) (q19 : 1 < q15) => have q24 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 1 _ _ _ q15 (@Money.payLeft 1 _ _ _ q15
                                                                              (@Money.payLeaf 0 1 q15))) q23 (Money.weakenEq _ _ q14) :); have q29 := (Money.payLt _ _ _ _ _ _ (Money.payLeft _ _ _ q22 _ q26)
                                                                              (Money.payRight _ _ _ q28 _ q27) q19 :); have q40 := (fun (q20 : 0 ≤ q3) => have q37 := (Money.stepTL _ _ _ (Money.payLt _ _ _ _ _ _ q35 q36 q17)
                                                                              (@Money.payLe 1 _ _ _ _ q3 (@Money.payZero 1 _) (@Money.payLeft 1 _ _ q32 q3 q21) q20) :); have q38 := (Money.stepTT _ _ _
                                                                              (Money.payLt _ _ _ _ _ _ q34 q35 q18) q37 :); have q39 := (Money.stepTT _ _ _ (Money.stepLT _ _ _ q24 q29) q38 :); (Money.crash _ q39 :) :);
                                                                              (Money.refuteLe _ _ q40 :)
                                                                            have q54 := Money.payLeft _ _ _ (Money.scale 0 q4) _ (Money.payLeaf 1 1 (log 1))
                                                                            let q55 := Money.scale 2 q6 + Money.scale 1 (log t)
                                                                            have q56 := Money.payRight _ _ _ (Money.scale 1 (log 1)) _ (Money.payLeaf 0 1 q4)
                                                                            have q63 := fun (q58 : 0 < q3) (q59 : 0 ≤ t) => have q62 := (fun (q60 : q2 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulBN _ _ q60 q59) q58 :);
                                                                              (Money.refuteLe _ _ q62 :)
                                                                            have q68 := fun (q42 : 1 < q15 → q15 = q3 → 1 < q3) (q43 : q2 ≤ 1) (q44 : 0 ≤ t) (q45 : log t ≤ log 1) (q46 : log 1 = 0) (q47 : 1 < q15) (q48 : @LT.lt ℝ _ 0 1) =>
                                                                              have q67 := (fun (q49 : 0 < q3) => have q50 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 1 q11 _ q7 q4 (@Money.payRight 1 _ _ _ q4 (@Money.payLeaf 0 1 q4))) q13
                                                                              (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q49)) :); have q51 := (Money.stepLL _ _ _ (@Money.payLe 1 _ _ _ _ _ (Money.payLeft _ _ _ q7 _ q5) q8
                                                                              (@Money.weakenEq _ _ q46)) q50 :); have q52 := (q42 q47 (Money.DB.absPos _ (Money.relax _ _ q49)) :); have q53 := (Money.Bridge.cmpLt _ _ _
                                                                              (Money.Bridge.right 1) _ _ _ (Money.Bridge.right q3) q48 q52 :); have q57 := (Money.payLt _ _ _ _ _ _ (Money.payLeft _ _ _ q55 _ q54)
                                                                              (Money.payLeft _ _ _ q55 _ q56) q53 :); have q64 := (Money.Bridge.cmpLe _ _ _ (Money.Bridge.right q2) _ _ _ (Money.Bridge.right 1)
                                                                              (Money.protectCut _ q63 q49 q44) q43 :); have q65 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 1 q7 q55 _ q6 q10) (Money.payLeft _ _ _ q7 _ q5) q64 :);
                                                                              have q66 := (Money.stepLT _ _ _ (@Money.payLe 1 _ _ _ _ _ (Money.payRight _ _ _ q11 _ q12) (@Money.payLeft 1 q11 _ _ _ (@Money.payLeft 1 _ _ _ _
                                                                              (Money.payLeaf 1 1 (log 1)))) q45) (Money.stepTL _ _ _ q57 q65) :); (Money.crash _ (Money.stepLT _ _ _ q51 q66) :) :); (Money.refuteLt _ _ q67 :)
                                                                            let q72 := Money.scale 1 q3
                                                                            have q73 := Money.payLeft _ _ _ (q72 + q31) _ (Money.payLeaf 0 1 1)
                                                                            have q74 := Money.payRight _ _ _ q72 _ (Money.payLeaf 1 1 q15)
                                                                            have q78 := fun (q69 : 1 < q15) (q70 : q15 = q3) => have q75 := (Money.payLt _ _ _ _ _ _ q73 (Money.payRight _ _ _ (Money.scale 0 1) _ q74) q69 :); have q77 := (fun
                                                                              (q71 : q3 ≤ 1) => have q76 := (Money.stepLL _ _ _ (@Money.payLe 1 _ _ _ q3 _ (@Money.payRight 1 _ _ _ q3 (@Money.payLeft 1 q25 q72 _ q3 (Money.payLeaf 0 1 q3)))
                                                                              (@Money.payLeft 1 _ _ _ _ (Money.payLeaf 0 1 1)) q71) (@Money.payLe 1 _ _ _ q15 q3 (@Money.payRight 1 _ _ _ q15 (@Money.payRight 1 q31 _ q25 q15
                                                                              (Money.payLeaf 1 1 q15))) (@Money.payRight 1 _ _ _ q3 (@Money.payLeft 1 q25 q72 q31 q3 (Money.payLeaf 0 1 q3))) (@Money.weakenEq q15 q3 q70)) :); (Money.crash _
                                                                              (Money.stepTL _ _ _ q75 q76) :) :); (Money.refuteLe _ _ q77 :)
                                                                            let q80 := |q2|
                                                                            have q83 := Money.payLeft _ _ _ (Money.scale 1 q80) _ (Money.payLeaf 0 1 q2)
                                                                            have q84 := Money.payRight _ _ _ (Money.scale 0 q2) _ (Money.payLeaf 1 1 q80)
                                                                            have q88 := fun (q79 : q2 ≤ q80) (q81 : q80 ≤ 1) => have q85 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ (Money.scale 1 1) _ q83) (Money.payRight _ _ _
                                                                              (Money.scale 1 1) _ q84) q79 :); have q87 := (fun (q82 : 1 < q2) => have q86 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ _ q2 (@Money.payLeft 1 _ _ _ _
                                                                              (Money.payLeaf 0 1 1)) (@Money.payRight 1 _ _ _ q2 (@Money.payLeft 1 _ _ _ q2 (Money.payLeaf 0 1 q2))) q82) (@Money.payLe 1 _ _ _ q80 _
                                                                              (@Money.payRight 1 _ _ _ q80 (@Money.payRight 1 _ _ _ q80 (Money.payLeaf 1 1 q80))) (@Money.payLeft 1 _ _ _ _ (Money.payLeaf 0 1 1)) q81) :); (Money.crash _
                                                                              (Money.stepLT _ _ _ q85 q86) :) :); (Money.refuteLt _ _ q87 :)
                                                                            have q89 := Money.NormLemma.co abs _ _ (Money.Translate.rsub D' D)
                                                                            have q90 := Money.Translate.r_le _ _ _ _ q89 (Money.NormLemma.rr 1)
                                                                            have q91 := Money.protectCut _ q88 (Money.DB.absA q2) (Money.Translate.yes _ _ q90 hi)
                                                                            have q92 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr t) (Money.Translate.rsub D' D)
                                                                            have q93 := Money.NormLemma.tr _ _ _ q92 (Money.NormLemma.ticomm t q2)
                                                                            have q94 := Money.Translate.r_le _ _ _ _ (Money.NormLemma.co abs _ _ q93) (Money.NormLemma.rr 1)
                                                                            have q102 := Money.payRight _ _ _ q72 _ (Money.payLeaf 0 1 q15)
                                                                            have q103 := Money.payLeft _ _ _ (Money.scale 0 q15) _ (Money.payLeaf 0 1 q3)
                                                                            have q104 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ (Money.scale 1 1) _ q103)
                                                                            have q109 := fun (q99 : q15 = q16) (q100 : 1 < q15) => have q105 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ (Money.scale 1 1) _ q102) q104
                                                                              (Money.weakenEq _ _ q99) :); have q108 := (fun (q101 : q16 ≤ 1) => have q106 := (Money.payLe _ _ _ _ _ _ (@Money.payNeg 1 _ _ q3 (@Money.payRight 1 _ _ _ q3
                                                                              (@Money.payLeft 1 q25 q72 q31 q3 (Money.payLeaf 0 1 q3)))) q73 q101 :); have q107 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ _ q15 (@Money.payLeft 1 _ _ _ _
                                                                              (Money.payLeaf 0 1 1)) (@Money.payRight 1 _ _ _ q15 (@Money.payRight 1 _ q31 q25 q15 (Money.payLeaf 0 1 q15))) q100) q106 :); (Money.crash _
                                                                              (Money.stepLT _ _ _ q105 q107) :) :); (Money.refuteLe _ _ q108 :)
                                                                            have q118 := fun (q113 : q3 < 0) (q114 : 0 ≤ t) => have q117 := (fun (q115 : 0 ≤ q2) => Money.absurdLe _ _ (Money.DB.mulNN _ _ q115 q114) q113 :);
                                                                              (Money.refuteLe _ _ q117 :)
                                                                            have q122 := Money.payLeft _ _ _ (Money.scale 1 q80) _ (Money.payLeaf 1 1 q2)
                                                                            have q123 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ (Money.scale 1 1) _ q122)
                                                                            have q125 := Money.payLeft _ _ _ (Money.scale 2 q2 + Money.scale 2 q80) _ (Money.payLeaf 0 1 1)
                                                                            have q126 := Money.payLeft _ _ _ (Money.scale 2 q80) _ (Money.payLeaf 1 1 q2)
                                                                            have q127 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ (Money.scale 0 1) _ q126)
                                                                            have q130 := fun (q119 : -q2 ≤ q80) (q120 : q80 ≤ 1) => have q124 := (Money.payLe _ _ _ _ _ _ q123 (@Money.payRight 1 _ _ _ q80 (@Money.payRight 1 _ _ _ q80
                                                                              (Money.payLeaf 1 1 q80))) q119 :); have q129 := (fun (q121 : 1 < -q2) => have q128 := (Money.stepTL _ _ _ (Money.payLt _ _ _ _ _ _ q125 q127 q121)
                                                                              (@Money.payLe 1 _ _ _ q80 _ (@Money.payRight 1 _ _ _ q80 (@Money.payRight 1 _ _ _ q80 (Money.payLeaf 1 1 q80))) (@Money.payLeft 1 _ _ _ _
                                                                              (Money.payLeaf 0 1 1)) q120) :); (Money.crash _ (Money.stepLT _ _ _ q124 q128) :) :); (Money.refuteLt _ _ q129 :)
                                                                            have q131 := Money.protectCut _ q130 (Money.DB.absB q2) (Money.Translate.yes _ _ q90 hi)
                                                                            have q136 := fun (q1 : ¬|t * (D' - D)| ≤ 1) => have q95 := (Money.refuteLe _ _ (Money.Translate.no _ _ q94 q1) :); have q96 := (Money.protectCut _ q68
                                                                              (Money.protectCut _ q78) q91 (Money.relax _ _ ht) (Money.DB.logPosLe _ _ ht ht') log_one q95 Money.DB.onePos :); have q97 := (Money.protectCut _ q41
                                                                              (Money.DB.absNeg _ q96) Money.LogConst.upper Money.LogConst.lower q95 :); have q98 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 1 _ _ q7 q4
                                                                              (@Money.payRight 1 _ _ _ q4 (@Money.payLeaf 0 1 q4))) q13 (Money.weakenEq _ _ (Money.DB.mulLogM _ _ q97)) :); have q110 := (Money.protectCut _ q109
                                                                              (Money.DB.absNeg _ q96) q95 :); have q111 := (Money.Bridge.cmpLt _ _ _ (Money.Bridge.right 1) _ _ _ (Money.Bridge.left q3) Money.DB.onePos q110 :);
                                                                              have q112 := (Money.payLt _ _ _ _ _ _ (Money.payLeft _ _ _ q55 _ q54) (Money.payLeft _ _ _ q55 _ q56) q111 :); have q132 := (Money.Bridge.cmpLe _ _ _
                                                                              (Money.Bridge.left q2) _ _ _ (Money.Bridge.right 1) (Money.protectCut _ q118 q97 (Money.relax _ _ ht)) q131 :); have q133 := (Money.payLe _ _ _ _ _ _
                                                                              (@Money.payRight 1 q7 q55 _ q6 q10) (Money.payLeft _ _ _ q7 _ q5) q132 :); have q134 := (Money.stepLT _ _ _ (@Money.payLe 1 _ _ _ _ _
                                                                              (Money.payRight _ _ _ q11 _ q12) (Money.payLeft _ _ _ q55 _ q54) (Money.DB.logPosLe _ _ ht ht')) (Money.stepTL _ _ _ q112 q133) :);
                                                                              have q135 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q9 q98) q134 :); (Money.crash _ q135 :)
                                                                            exact Classical.byContradiction q136)))).2
  conv_lhs =>
    rw [show t * D' = t * D + t * (D' - D) by ring, exp_add, ← mul_sub_one]
  gcongr
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := D' + -D
   let q3 := q2 * t
   let q4 := log q3
   let q5 := Money.scale 2 q4
   let q6 := Money.scale 2 (log 1) + (q5 + Money.scale 2 (log q2))
   let q7 := t ^ 2
   let q8 := q3 ^ 2
   let q9 := log q8
   let q10 := Money.scale 1 (log q7) + Money.scale 1 q9
   let q11 := Money.scale 2 (log t) + q10
   have q12 := Money.payScale 1 2 (q6 + (Money.scale 0 (log t) + q10)) (q6 + q11) (log t) (@Money.payRight 2 _ _ _ _ (@Money.payLeft 2 _ _ _ _ (@Money.payLeaf 0 2 _)))
   have q13 := Money.payLeft _ _ _ (Money.scale 1 q9) _ (Money.payLeaf 1 1 (log q7))
   have q14 := Money.payRight _ _ _ (Money.scale 0 (log t)) _ q13
   have q15 := Money.payLe _ _ _ _ _ _ q12 (Money.payRight _ _ _ q6 _ q14) (Money.flipEq _ _ (Money.DB.powLog t 2))
   have q16 := Money.payRight _ _ _ (Money.scale 2 (log q7)) _ (Money.payLeaf 0 1 q9)
   have q17 := Money.payRight _ _ _ (Money.scale 0 (log t)) _ q16
   let q18 := Money.scale 0 (log t) + (Money.scale 2 (log q7) + Money.scale 0 q9)
   have q19 := Money.payLeft _ _ _ (Money.scale 2 (log q2)) _ (Money.payLeaf 2 2 q4)
   have q20 := Money.payRight _ _ _ (Money.scale 2 (log 1)) _ q19
   have q21 := Money.payScale 1 2 (q6 + q18) (Money.scale 2 (log 1) + (Money.scale 4 q4 + Money.scale 2 (log q2)) + q18) q4 (Money.payLeft _ _ _ q18 _ q20)
   have q22 := Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q6 _ q17) q21 (Money.weakenEq _ _ (Money.DB.powLog q3 2))
   have q23 := Money.payLeft _ _ _ (Money.scale 4 q4 + Money.scale 2 (log q2)) _ (Money.payLeaf 0 2 (log 1))
   have q24 := Money.payZero 2 (Money.scale 0 (log 1) + (Money.scale 4 q4 + Money.scale 2 (log q2)) + q18)
   have q25 := Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q18 _ q23) q24 (Money.weakenEq _ _ log_one)
   have q26 := Money.stepLL _ _ _ q15 (Money.stepLL _ _ _ q22 q25)
   have q27 := Money.payRight _ _ _ q5 _ (Money.payLeaf 2 2 (log q2))
   have q28 := Money.payRight _ _ _ (Money.scale 0 (log 1)) _ q27
   have q29 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q18 _ q28) (@Money.payRight 2 q18 _ _ _ (@Money.payLeft 2 _ _ _ _ (@Money.payLeaf 0 2 _)))
   have q35 := fun (q30 : 0 < q8) (q31 : q3 ≤ 0) => have q34 := (fun (q32 : 0 ≤ q3) => Money.absurdLe _ _ (Money.DB.powZero _ 1 q32 q31) q30 :); (Money.refuteLe _ _ q34 :)
   let q37 := q3 + q7
   let q39 := -q3
   let q41 := rexp q3 + -1
   let q42 := q41 + q39
   let q47 := Money.scale 1 q37 + Money.scale 1 q39
   let q48 := Money.scale 1 q42
   let q49 := q48 + Money.scale 1 q8
   let q50 := Money.scale 1 q3
   let q51 := Money.scale 1 q41
   have q52 := Money.payRight _ _ _ q51 _ (Money.payLeaf 0 1 q7)
   have q53 := Money.payLeft _ _ _ (q47 + q49) _ (Money.payRight _ _ _ q50 _ q52)
   have q54 := Money.payPlus _ _ _ _ _ _ (@Money.payLeft 1 _ _ _ q3 (@Money.payLeft 1 _ _ _ q3 (@Money.payLeaf 0 1 q3))) q53
   let q55 := q51 + Money.scale 0 q7
   have q56 := Money.payRight _ _ _ (Money.scale 0 q3 + q55) _ (@Money.payLeft 1 q47 _ q49 q37 (@Money.payLeft 1 _ _ _ q37 (@Money.payLeaf 1 1 q37)))
   have q58 := Money.payLeft _ _ _ (Money.scale 2 q37 + Money.scale 1 q39 + q49) _ (Money.payLeft _ _ _ q55 _ (Money.payLeaf 0 1 q3))
   let q59 := q50 + q55
   have q60 := Money.payRight _ _ _ (Money.scale 2 q37) _ (Money.payLeaf 1 1 q39)
   have q61 := Money.payRight _ _ _ q59 _ (Money.payLeft _ _ _ q49 _ q60)
   have q63 := Money.payLeft _ _ _ (Money.scale 2 q37 + Money.scale 1 q39 + q49) _ (@Money.payRight 1 _ q55 q50 q41 (@Money.payLeft 1 _ q51 _ q41 (@Money.payLeaf 0 1 q41)))
   let q64 := q50 + (Money.scale 0 q41 + Money.scale 0 q7)
   have q65 := Money.payLeft _ _ _ (Money.scale 1 q8) _ (Money.payLeaf 1 1 q42)
   have q66 := Money.payRight _ _ _ (Money.scale 2 q37 + Money.scale 1 q39) _ q65
   have q69 := Money.payLeft _ _ _ (Money.scale 1 q39) _ (Money.payLeaf 1 1 q37)
   have q70 := Money.payLeft _ _ _ (Money.scale 2 q42 + Money.scale 1 q8) _ q69
   have q71 := Money.payLeft _ _ _ (q47 + (Money.scale 2 q42 + Money.scale 1 q8)) _ (@Money.payRight 1 _ q55 q50 q41 (@Money.payLeft 1 _ q51 _ q41 (@Money.payLeaf 0 1 q41)))
   have q73 := Money.payRight _ _ _ q59 _ (@Money.payRight 1 q49 _ q47 q8 (@Money.payRight 1 _ _ q48 q8 (@Money.payLeaf 1 1 q8)))
   have q75 := Money.payRight _ _ _ (q50 + (q51 + Money.scale 1 q7)) _ (@Money.payRight 1 q49 _ q47 q8 (@Money.payRight 1 _ _ q48 q8 (@Money.payLeaf 1 1 q8)))
   have q80 := fun (q36 : q37 = q37) (q38 : q39 = q39) (q40 : q42 = q42) (q43 : q37 < q41) (q44 : q42 ≤ q8) (q45 : 0 < q7) => have q57 := (Money.payLe _ _ _ _ _ _ q54 q56 (Money.flipEq _ _ q36) :); have q62 := (Money.payLe _ _ _ _ _ _
     (Money.payNeg _ _ _ _ q58) q61 (Money.flipEq _ _ q38) :); have q67 := (Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q63 q61) (Money.payRight _ _ _ q64 _ q66) (Money.flipEq _ _ q40) :); have q68 := (Money.stepLL _ _ _ q57
     (Money.stepLL _ _ _ q62 q67) :); have q72 := (Money.payLt _ _ _ _ _ _ (Money.payRight _ _ _ q64 _ q70) q71 q43 :); have q74 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 1 _ _ q59 q42 (@Money.payRight 1 q49 _ q47 q42 q65)) q73 q44 :);
     have q79 := (fun (q46 : q8 ≤ 0) => have q76 := (Money.payLe _ _ _ _ _ _ q75 (@Money.payZero 1 _) q46 :); have q77 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ _ q7 (@Money.payZero 1 _) (@Money.payLeft 1 q59 _ _ q7
     (Money.payRight _ _ _ q50 _ q52)) q45) q76 :); have q78 := (Money.stepTT _ _ _ (Money.stepTL _ _ _ q72 q74) q77 :); (Money.crash _ (Money.stepLT _ _ _ q68 q78) :) :); (Money.refuteLe _ _ q79 :)
   have q81 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr t) (Money.Translate.rsub D' D)
   have q82 := Money.NormLemma.tr _ _ _ q81 (Money.NormLemma.ticomm t q2)
   have q83 := Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (Money.NormLemma.co rexp _ _ q82) (Money.NormLemma.rr (-1))
   have q84 := Money.NormLemma.tr _ _ _ (Money.Translate.rsub (rexp (t * (D' - D))) 1) q83
   have q85 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ (Money.NormLemma.rr t) (Money.NormLemma.qp_nat 1)
   have q86 := Money.NormLemma.tr _ _ _ q85 (Money.NormLemma.rpnat t 1)
   have q87 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN t 2) q86
   have q88 := Money.Translate.r_le _ _ _ _ q84 (Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q82 q87)
   have q90 := Money.NormLemma.tr _ _ _ (@Money.Translate.rsub _ _) (@Money.NormLemma.co₂ _ _ q41 _ q39 (@Money.NormLemma.tr _ _ q41 (@Money.Translate.rsub _ _) q83) (@Money.NormLemma.co _ _ q3 q82))
   have q91 := Money.Translate.r_le _ _ _ _ q90 (@Money.NormLemma.tr _ _ q8 (@Money.Translate.rpowN _ _) (@Money.NormLemma.tr _ _ q8 (@Money.NormLemma.co₂ _ _ q3 _ _ q82 (Money.NormLemma.qp_nat 1)) (@Money.NormLemma.rpnat q3 1)))
   let q101 := Money.scale 0 (log 1) + (q5 + Money.scale 4 (log q2))
   have q102 := Money.payLeft _ _ _ (Money.scale 0 q9) _ (Money.payLeaf 1 1 (log q7))
   have q103 := Money.payRight _ _ _ (Money.scale 2 (log t)) _ q102
   have q104 := Money.payRight _ _ _ (Money.scale 1 (log q7)) _ (Money.payLeaf 0 1 q9)
   have q105 := Money.payRight _ _ _ (Money.scale 2 (log t)) _ q104
   have q112 := fun (q107 : 0 < q3) (q108 : 0 ≤ t) => have q111 := (fun (q109 : q2 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulBN _ _ q109 q108) q107 :); (Money.refuteLe _ _ q111 :)
   have q117 := fun (q93 : q2 ≤ 1) (q94 : log q7 < q9) (q95 : 0 ≤ t) (q96 : log 1 = 0) (q97 : q9 = q5) (q98 : log q7 = Money.scale 2 (log t)) => have q100 := (Money.stepLL _ _ _ (@Money.payLe 1 _ _ _ _ _ q12 (Money.payRight _ _ _ q6 _ q14)
     (@Money.flipEq _ _ q98)) (@Money.stepLL _ _ _ (@Money.payLe 1 _ _ _ q9 q5 (Money.payRight _ _ _ q6 _ q17) q21 (@Money.weakenEq q9 q5 q97)) (@Money.payLe 2 _ _ _ _ _ (Money.payLeft _ _ _ q18 _ q23) q24 (@Money.weakenEq _ _ q96))) :);
     have q106 := (Money.payLt _ _ _ _ _ _ (Money.payRight _ _ _ q101 _ q103) (Money.payRight _ _ _ q101 _ q105) q94 :); have q116 := (fun (q99 : 0 < q3) => have q113 := (Money.Bridge.cmpLe _ _ _ (Money.Bridge.right q2) _ _ _
     (Money.Bridge.right 1) (Money.protectCut _ q112 q99 q95) q93 :); have q114 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 2 _ q101 q11 _ q28) (@Money.payLeft 2 _ q6 q11 _ (@Money.payLeft 2 _ _ _ _ (Money.payLeaf 0 2 (log 1)))) q113 :);
     have q115 := (Money.stepLT _ _ _ (@Money.payLe 2 _ _ _ q4 _ (@Money.payLeft 2 _ _ q18 q4 (@Money.payRight 2 _ _ _ q4 q19)) q29 (@Money.weakenEq q4 _ (@Money.DB.mulLogP q2 t q99))) (Money.stepTL _ _ _ q106 q114) :); (Money.crash _
     (Money.stepLT _ _ _ q100 q115) :) :); (Money.refuteLt _ _ q116 :)
   let q119 := |q2|
   have q122 := Money.payLeft _ _ _ (Money.scale 1 q119) _ (Money.payLeaf 0 1 q2)
   have q123 := Money.payRight _ _ _ (Money.scale 0 q2) _ (Money.payLeaf 1 1 q119)
   have q127 := fun (q118 : q2 ≤ q119) (q120 : q119 ≤ 1) => have q124 := (Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ (Money.scale 1 1) _ q122) (Money.payRight _ _ _ (Money.scale 1 1) _ q123) q118 :); have q126 := (fun (q121 : 1 < q2) =>
     have q125 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ _ q2 (@Money.payLeft 1 _ _ _ _ (@Money.payLeaf 0 1 _)) (@Money.payRight 1 _ _ _ q2 (@Money.payLeft 1 _ _ _ q2 (Money.payLeaf 0 1 q2))) q121) (@Money.payLe 1 _ _ _ q119 _
     (@Money.payRight 1 _ _ _ q119 (@Money.payRight 1 _ _ _ q119 (Money.payLeaf 1 1 q119))) (@Money.payLeft 1 _ _ _ _ (@Money.payLeaf 0 1 _)) q120) :); (Money.crash _ (Money.stepLT _ _ _ q124 q125) :) :); (Money.refuteLt _ _ q126 :)
   have q128 := Money.NormLemma.co abs _ _ (Money.Translate.rsub D' D)
   have q129 := Money.Translate.r_le _ _ _ _ q128 (Money.NormLemma.rr 1)
   have q130 := Money.protectCut _ q127 (Money.DB.absA q2) (Money.Translate.yes _ _ q129 hi)
   have q141 := fun (q131 : q37 = q37) (q132 : q39 = q39) (q133 : q42 = q42) (q134 : q37 < q41) (q135 : q42 ≤ q8) => have q137 := (Money.stepLL _ _ _ (@Money.payLe 1 _ _ _ q37 q37 q54 q56 (@Money.flipEq q37 q37 q131)) (@Money.stepLL _ _ _
     (@Money.payLe 1 _ _ _ q39 q39 (Money.payNeg _ _ _ _ q58) q61 (@Money.flipEq q39 q39 q132)) (@Money.payLe 1 _ _ _ q42 q42 (Money.payPlus _ _ _ _ _ _ q63 q61) (Money.payRight _ _ _ q64 _ q66) (@Money.flipEq q42 q42 q133))) :);
     have q140 := (fun (q136 : q8 ≤ q7) => have q138 := (Money.stepLL _ _ _ (@Money.payLe 1 _ _ _ q42 q8 (@Money.payRight 1 _ _ q59 q42 (@Money.payRight 1 q49 _ q47 q42 q65)) q73 q135) (@Money.payLe 1 _ _ _ q8 q7 q73 q53 q136) :);
     have q139 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ q37 q41 (Money.payRight _ _ _ q64 _ q70) q71 q134) q138 :); (Money.crash _ (Money.stepLT _ _ _ q137 q139) :) :); (Money.refuteLe _ _ q140 :)
   have q152 := fun (q147 : q3 < 0) (q148 : 0 ≤ t) => have q151 := (fun (q149 : 0 ≤ q2) => Money.absurdLe _ _ (Money.DB.mulNN _ _ q149 q148) q147 :); (Money.refuteLe _ _ q151 :)
   have q157 := Money.payLeft _ _ _ (Money.scale 1 q119) _ (Money.payLeaf 1 1 q2)
   have q158 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ (Money.scale 1 1) _ q157)
   have q160 := Money.payLeft _ _ _ (Money.scale 2 q2 + Money.scale 2 q119) _ (Money.payLeaf 0 1 1)
   have q161 := Money.payLeft _ _ _ (Money.scale 2 q119) _ (Money.payLeaf 1 1 q2)
   have q162 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ (Money.scale 0 1) _ q161)
   have q165 := fun (q154 : -q2 ≤ q119) (q155 : q119 ≤ 1) => have q159 := (Money.payLe _ _ _ _ _ _ q158 (@Money.payRight 1 _ _ _ q119 (@Money.payRight 1 _ _ _ q119 (Money.payLeaf 1 1 q119))) q154 :); have q164 := (fun (q156 : 1 < -q2) =>
     have q163 := (Money.stepTL _ _ _ (Money.payLt _ _ _ _ _ _ q160 q162 q156) (@Money.payLe 1 _ _ _ q119 _ (@Money.payRight 1 _ _ _ q119 (@Money.payRight 1 _ _ _ q119 (Money.payLeaf 1 1 q119))) (@Money.payLeft 1 _ _ _ _
     (Money.payLeaf 0 1 1)) q155) :); (Money.crash _ (Money.stepLT _ _ _ q159 q163) :) :); (Money.refuteLt _ _ q164 :)
   have q166 := Money.protectCut _ q165 (Money.DB.absB q2) (Money.Translate.yes _ _ q129 hi)
   have q171 := fun (q1 : ¬rexp (t * (D' - D)) - 1 ≤ t * (D' - D) + t ^ 2) => have q89 := (Money.refuteLe _ _ (Money.Translate.no _ _ q88 q1) :); have q92 := (Money.protectCut _ q80 (Money.NormLemma.rr q37) (Money.NormLemma.rr q39)
     (Money.NormLemma.rr q42) q89 (Money.Translate.yes _ _ q91 h1) (Money.DB.evenPos _ 2 ht) :); have q142 := (Money.protectCut _ q141 (Money.NormLemma.rr q37) (Money.NormLemma.rr q39) (Money.NormLemma.rr q42) q89
     (Money.Translate.yes _ _ q91 h1) :); have q143 := (Money.Bridge.cmpLt _ _ _ (Money.Bridge.right q7) _ _ _ (Money.Bridge.right q8) (Money.DB.evenPos _ 2 ht) q142 :); have q144 := (Money.protectCut _ q117 q130 q143
     (Money.relax _ _ ht) log_one (Money.DB.powLog q3 2) (Money.DB.powLog t 2) :); have q145 := (Money.DB.mulLogM _ _ (Money.protectCut _ q35 q92 q144) :); have q146 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 2 _ _ q18 q4
     (@Money.payRight 2 _ _ _ q4 q19)) q29 (Money.weakenEq _ _ q145) :); have q153 := (Money.protectCut _ q152 (Money.protectCut _ q35 q92 q144) (Money.relax _ _ ht) :); have q167 := (Money.Bridge.cmpLe _ _ _ (Money.Bridge.left q2) _ _ _
     (Money.Bridge.right 1) q153 q166 :); have q168 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 2 _ q101 q11 _ q28) (@Money.payLeft 2 _ q6 q11 _ (@Money.payLeft 2 _ _ _ _ (Money.payLeaf 0 2 (log 1)))) q167 :);
     have q169 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ _ q9 (Money.payRight _ _ _ q101 _ q103) (Money.payRight _ _ _ q101 _ q105) q143) q168 :); have q170 := (Money.stepLT _ _ _ q26 (Money.stepLT _ _ _ q146 q169) :);
     (Money.crash _ q170 :)
   exact Classical.byContradiction q171)

/-- Exponential price for one cut drifts back when high enough. -/
private lemma delta_sum [Nonempty I] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∑ i, ∑ j, (exp (t * gap x z ((Equiv.swap i j).trans σ)) - exp (t * gap x z σ)) ≤
      2 * (Nat.card I : ℝ) * (exp (t ^ 2 * Nat.card I / 2) - exp (t * gap x z σ)) := by
  have h i j : |gap x z ((Equiv.swap i j).trans σ) - gap x z σ| ≤ 1 := by
    rw [inc, abs_mul]
    have aux (p q : Prop) : |ind p - ind q| ≤ 1 := by unfold ind; split_ifs <;> norm_num
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (aux _ _) (abs_nonneg _) (aux _ _)
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => delta ht ht' (h i j)))) ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [drift]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have tan := add_one_le_exp (t ^ 2 * Nat.card I / 2 - t * gap x z σ)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at tan
  linear_combination 2 * (Nat.card I : ℝ) * tan

end Swap

/-- Mixer principle for any finite family of cuts. -/
lemma potential [Finite I] [Nonempty I] [Finite K] (x z : K → I → Prop)
    {t v : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hv : Nat.card K ≤ exp v) :
    ∃ σ : Equiv.Perm I, ∀ k, t * gap (x k) (z k) σ ≤ v + t ^ 2 * Nat.card I / 2 := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite K
  let pot σ := ∑ k, exp (t * gap (x k) (z k) σ)
  let := Fintype.ofFinite (Equiv.Perm I)
  obtain ⟨σ, _, min⟩ := Finset.univ.exists_min_image pot Finset.univ_nonempty
  have h : 0 ≤ ∑ i, ∑ j, (pot ((Equiv.swap i j).trans σ) - pot σ) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      sub_nonneg.mpr (min _ (Finset.mem_univ _))))
  unfold pot at h
  simp only [← Finset.sum_sub_distrib] at h
  conv at h =>
    rhs
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm] at h
  -- Nonnegative total drift implies potential bound.
  have g := h.trans (Finset.sum_le_sum (fun k _ => delta_sum (x k) (z k) σ ht ht'))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card] at g
  have pos : 0 < (Nat.card I : ℝ) := by exact_mod_cast Nat.card_pos
  have total := sub_nonneg.mp (nonneg_of_mul_nonneg_right g (by positivity))
  refine ⟨σ, fun k => ?_⟩
  rw [← exp_le_exp, exp_add]
  refine le_trans ?_ (total.trans (by gcongr))
  exact Finset.single_le_sum (fun i _ => (exp_pos (t * gap (x i) (z i) σ)).le) (Finset.mem_univ k)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
