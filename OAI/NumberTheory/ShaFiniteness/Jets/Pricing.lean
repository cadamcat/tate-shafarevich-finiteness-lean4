-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Mount
public import OAI.NumberTheory.ShaFiniteness.Jets.Collect
public import OAI.NumberTheory.ShaFiniteness.Jets.Postage
public import OAI.NumberTheory.ShaFiniteness.Jets.OnPort

/-!
## Height per term
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

lemma mount_on {D : Script} {A : Obj.{0}} [HIdx A] {p : HP D.S A}
    {X : HMatrix A A D.K} : OnPort p (mount D p X) := ⟨_,rfl⟩

variable {E : Geo} {u : Param} {M : Type}

/-- Budget share in the switch center. -/
def share (u : Param) (s : ℝ) : u.Index → ℝ
  | none => s * u.X ^ 38
  | some _ => s / u.cap

def Normal (E : Geo) (u : Param) : Prop :=
  asum (fun w => Real.log (E.slack w)) ≤ u.L

set_option maxHeartbeats 4000000 in
lemma allowance_limit (h : Normal E u) {s : ℝ} (hs : 0 < s)
    (i : u.Index) (P) (hp : height E P ≤ u.allowance i)
    {j n : ℝ} (hj : 0 ≤ j) (hle : j ≤ 2 * (n * u.jScale s i)) (hn : 0 ≤ n) :
    j * (650 * allowanceBase E (u.lvl i) P) ≤ n * share u s i := by
  let b : ℝ := i.elim (u.X^33) (fun _ => u.X^(151*Param.B))
  have hb : 650 * allowanceBase E (u.lvl i) P ≤ b := by
    have hc : allowanceBase E (u.lvl i) P ≤ 3 * u.L + 2 * Real.log (u.lvl i) +
        (u.lvl i:ℝ)^2 * u.allowance i :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)
        (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
    apply (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 650)).trans
    cases i <;> simp only [Param.lvl, Param.allowance, b, Option.elim]
    all_goals (first
               | (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 648)
                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q5 := 650 * (3 * Param.L u + 2 * Real.log (Nat.cast (Param.dF u)) + Nat.cast (Param.dF u) ^ 2 * Param.X u ^ 22)
                  let q6 : ℝ := Nat.cast (Param.r u)
                  let q7 := Real.log (q6 ^ 5)
                  have q8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 14196736 q7)
                  let q9 := Real.log q6
                  let q10 := HeckeWeil.Money.scale 234246144 q9
                  let q11 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + q10
                  let q12 := Real.log (q6 ^ 33)
                  let q13 := HeckeWeil.Money.scale 7098368 q12
                  let q14 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532 (Real.log 1) + q13
                  let q15 := Real.log q9
                  let q16 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q15
                  let q17 := Real.log (q6 ^ 22)
                  let q18 := HeckeWeil.Money.scale 7098368 q17
                  let q19 := (q6 ^ 5) ^ 2
                  let q20 := Real.log q19
                  let q21 := HeckeWeil.Money.scale 7098368 q20
                  let q22 := q18 + q21
                  let q23 := q16 + q22
                  let q24 := q14 + q23
                  have q25 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q8)
                  let q26 := q6 ^ 22 * q19
                  let q27 := Real.log q26
                  let q28 := HeckeWeil.Money.scale 7098368 q27
                  let q29 := HeckeWeil.Money.NormLemma.qp 299 0 * q9
                  let q30 := HeckeWeil.Money.NormLemma.qp 1 0 * q7
                  let q31 := q29 + q30
                  let q32 := q31 + q26
                  let q33 := HeckeWeil.Money.NormLemma.qp 649 0 * q32
                  let q34 := Real.log q33
                  let q35 := HeckeWeil.Money.scale 7098368 q34
                  let q36 := q28 + q35
                  let q37 := Real.log q32
                  let q38 := HeckeWeil.Money.scale 7098368 q37
                  let q39 := q38 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532 (Real.log (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q40 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0)) + q39
                  let q41 := q36 + q40
                  let q42 : ℝ := Nat.cast u.t
                  let q43 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q42
                  let q44 := Real.log q43
                  let q45 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q44
                  let q46 := Real.log q42
                  let q47 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q46
                  let q48 := q47 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  let q49 := q45 + q48 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))))
                  let q50 := q41 + q49
                  have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1) _
                    (HeckeWeil.Money.payLeaf 234246144 70983680 q9)
                  let q52 := HeckeWeil.Money.scale 0 q7
                  let q53 := q52 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q54 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q51)
                  let q55 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 305229824 q9 + q53 + q24 + q50
                  have q56 := HeckeWeil.Money.payScale 14196736 5 (q11 + q53 + q24 + q50) q55 q9 (HeckeWeil.Money.payLeft _ _ _ q50 _ q54)
                  have q57 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q6 5)
                  have q58 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q50 _ q25) q56 q57
                  have q59 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1) _
                    (HeckeWeil.Money.payLeaf 70983680 234246144 q9)
                  have q60 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q59)
                  let q61 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 70983680 q9 + q53
                  have q62 := HeckeWeil.Money.payScale 7098368 33 (q61 + q24 + q50) q55 q9 (HeckeWeil.Money.payLeft _ _ _ q50 _ q60)
                  have q63 := HeckeWeil.Money.payRight _ _ _ q61 _ (@HeckeWeil.Money.payLeft 7098368 q14 _ q23 q12 (@HeckeWeil.Money.payRight 7098368 q13 _ _ q12 (@HeckeWeil.Money.payLeaf 7098368 7098368 q12)))
                  have q64 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q6 33)
                  have q65 := HeckeWeil.Money.payLe _ _ _ _ _ _ q62 (HeckeWeil.Money.payLeft _ _ _ q50 _ q63) q64
                  let q66 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532
                    (Real.log 1) + HeckeWeil.Money.scale 14196736 q12
                  have q67 := HeckeWeil.Money.payRight _ _ _ q66 _ (@HeckeWeil.Money.payRight 7098368 _ q22 q16 q17 (@HeckeWeil.Money.payLeft 7098368 _ q18 q21 q17 (@HeckeWeil.Money.payLeaf 0 7098368 q17)))
                  have q68 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payRight _ _ _ q61 _ q67)
                  have q69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1) _
                    (HeckeWeil.Money.payLeaf 70983680 156164096 q9)
                  let q70 := HeckeWeil.Money.scale 0 q17
                  let q71 := q66 + (q16 + (q70 + q21))
                  have q72 := HeckeWeil.Money.payLeft _ _ _ q71 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q69)
                  let q73 := HeckeWeil.Money.scale 227147776 q9
                  let q74 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + q73
                  let q75 := q74 + q53
                  have q76 := HeckeWeil.Money.payScale 7098368 22 (q61 + q71 + q50) (q75 + q71 + q50) q9 (HeckeWeil.Money.payLeft _ _ _ q50 _ q72)
                  have q77 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q6 22)
                  have q78 := HeckeWeil.Money.payRight _ _ _ q70 _ (HeckeWeil.Money.payLeaf 0 7098368 q20)
                  have q79 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payRight _ _ _ q16 _ q78)
                  have q80 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payRight _ _ _ q75 _ q79)
                  let q81 := q16 + (q70 + HeckeWeil.Money.scale 0 q20)
                  let q82 := q66 + q81
                  let q83 := HeckeWeil.Money.scale 14196736 q7
                  let q84 := q83 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q85 := q74 + q84 + q82 + q50
                  have q86 := HeckeWeil.Money.payScale 7098368 2 (q75 + q82 + q50) q85 q7 (@HeckeWeil.Money.payLeft 14196736 _ _ q50 q7 (@HeckeWeil.Money.payLeft 14196736 q75 _ _ q7 (@HeckeWeil.Money.payRight 14196736 q53 _ q74 q7 q8)))
                  have q87 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (q6 ^ 5) 2)
                  have q88 := HeckeWeil.Money.payLeft _ _ _ q82 _
                    (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q74 q84 _
                    (@HeckeWeil.Money.payLeft 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q73 _
                    (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                  let q89 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + q73
                  let q90 := q89 + q84
                  let q91 := q90 + q82
                  let q92 := q91 + q50
                  have q93 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q92 q85 1
                    (HeckeWeil.Money.payLeft _ _ _ q50 _ q88)
                  have q94 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                  have q95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))) _ q94
                  have q96 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q95)
                  have q97 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payLeft _ _ _ q82 _ q96)
                  have q98 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808 1 q92 (q89 + (q83 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q82 + q50) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q97
                  have q99 := HeckeWeil.Money.payLe _ _ _ _ _ _ q93 q98 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                  have q100 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q86 q87) q99
                  have q101 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q68 q76 q77) q100
                  have q102 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q58 q65) q101
                  have q103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 q48 _ q45 _
                    (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 _ _ q47 _ (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 _)))
                  have q104 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q103)
                  have q105 := HeckeWeil.Money.payLe _ _ _ _ _ _ q97 q104 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                  have q106 := HeckeWeil.Money.payRight _ _ _ q90 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 q66 _ q81 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532 2415449464315848119017587485406225655616503808 _)))
                  let q107 := q45 + (q47 + HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                  let q108 := q107 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q109 := HeckeWeil.Money.payLeft _ _ _ (q41 + q108) _ q106
                  have q110 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2415449464315848119017587485406225655616503808 _) q109 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                  have q111 := HeckeWeil.Money.payLeft _ _ _ q108 _ (@HeckeWeil.Money.payRight 7098368 _ q40 q36 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q39 _ (@HeckeWeil.Money.payLeaf 0 7098368 _)))
                  let q112 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221932927340
                    (Real.log 1) + HeckeWeil.Money.scale 14196736 q12
                  let q113 := q112 + q81
                  let q114 := q90 + q113
                  have q115 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                  have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))) _ q115
                  let q117 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0)) + q39
                  let q118 := q36 + q117
                  have q119 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q116)
                  let q120 := q118 + (q107 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q121 := q114 + q120
                  have q122 := HeckeWeil.Money.payScale 7098368 1 (q114 + (q118 + q108)) q121 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q114 _ q119)
                  have q123 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0))
                  have q124 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))) _ q123
                  have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q124
                  have q126 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q125)
                  have q127 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q122 (HeckeWeil.Money.payRight _ _ _ q114 _ q126)
                  have q128 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q114 _ q111) q127 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 649 24 1 25 rfl))
                  have q129 := HeckeWeil.Money.stepLL _ _ _ q105 (HeckeWeil.Money.stepLL _ _ _ q110 q128)
                  have q130 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q130
                  have q132 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q131)
                  have q133 := HeckeWeil.Money.payLeft _ _ _ q120 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q132)
                  let q134 := q89 + (q83 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485316538368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                  let q135 := q134 + q113
                  have q136 := HeckeWeil.Money.payScale 7098368 1 q121 (q135 + q120) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q133
                  have q137 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))
                  have q138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0))) _ q137
                  have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q138
                  have q140 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q139)
                  have q141 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q136 (HeckeWeil.Money.payRight _ _ _ q135 _ q140)
                  have q142 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q114 _ q126) q141 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 25 1 1 12 rfl))
                  have q143 := HeckeWeil.Money.payLeft _ _ _ q117 _ (@HeckeWeil.Money.payRight 7098368 _ q35 q28 q34 (@HeckeWeil.Money.payLeaf 0 7098368 q34))
                  let q144 := q107 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q145 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q144 _ q143)
                  have q146 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))
                  let q147 := HeckeWeil.Money.scale 0 q34
                  let q148 := q28 + q147
                  have q149 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q146)
                  have q150 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q144 _ q149)
                  have q151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532 (Real.log
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 7098368 7098368 q37)
                  have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))) _ q151
                  have q153 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q152)
                  have q154 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q150 (HeckeWeil.Money.payRight _ _ _ q135 _ q153)
                  have q155 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q6)
                  have q156 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q6 16) q155
                  have q157 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.qp_nat 99)
                  have q158 := HeckeWeil.Money.NormLemma.ticomm q9 (HeckeWeil.Money.NormLemma.qp 99 0)
                  have q159 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q157 q158)
                  have q160 := HeckeWeil.Money.NormLemma.tr _ _ _ q159 (@HeckeWeil.Money.NormLemma.tr _ _ q29 (@HeckeWeil.Money.NormLemma.tiass' _ _ q9) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q9 q9
                    (@HeckeWeil.Money.NormLemma.qp_mul 2 0 99 0 299 0 rfl) (HeckeWeil.Money.NormLemma.rr q9)))
                  have q161 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 4)
                  have q162 := HeckeWeil.Money.NormLemma.tr _ _ _ q161 (HeckeWeil.Money.NormLemma.rpnat q6 4)
                  have q163 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q6 5) q162
                  have q164 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow (Param.r u) 5) q163
                  have q165 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.co Real.log _ _ q164)
                  have q166 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q160 q165
                  have q167 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 21)
                  have q168 := HeckeWeil.Money.NormLemma.tr _ _ _ q167 (HeckeWeil.Money.NormLemma.rpnat q6 21)
                  have q169 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q6 (Nat.cast (OfNat.ofNat (nat_lit 22)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 22) q168
                  have q170 := HeckeWeil.Money.Translate.rpowN (Nat.cast (Param.dF u)) 2
                  have q171 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u ^ OfNat.ofNat (nat_lit 5))) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ q170 (@HeckeWeil.Money.NormLemma.tr _ _ q19
                    (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q164 (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat _ 1))
                  have q172 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q171 q169
                  have q173 := HeckeWeil.Money.NormLemma.tr _ _ _ q172 (HeckeWeil.Money.NormLemma.ticomm q19 (q6 ^ 22))
                  have q174 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q166 q173
                  have q175 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 649) q174
                  have q176 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 32)
                  have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ q176 (HeckeWeil.Money.NormLemma.rpnat q6 32)
                  have q178 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q6 (Nat.cast (OfNat.ofNat (nat_lit 33)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 33) q177
                  have q179 := HeckeWeil.Money.Translate.r_le q5 _ _ _ q175 q178
                  let q183 := HeckeWeil.Money.scale 14196736 q37
                  let q184 := HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 649 0)) + (q183 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532
                    (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                  have q185 := HeckeWeil.Money.payLeft _ _ _ q184 _ (@HeckeWeil.Money.payLeft 7098368 _ q28 q147 q27 (@HeckeWeil.Money.payLeaf 0 7098368 q27))
                  have q186 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q144 _ q185)
                  have q187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q20) _ (HeckeWeil.Money.payLeaf 0 7098368 q17)
                  have q188 := HeckeWeil.Money.payRight _ _ _ q112 _ (HeckeWeil.Money.payRight _ _ _ q16 _ q187)
                  let q189 := HeckeWeil.Money.scale 0 q27
                  let q190 := q189 + q147
                  let q191 := q190 + q184
                  let q192 := q191 + q144
                  have q193 := HeckeWeil.Money.payLeft _ _ _ q192 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q188)
                  have q194 := HeckeWeil.Money.payRight _ _ _ q134 _ (@HeckeWeil.Money.payRight 7098368 _ q23 q112 q20 (@HeckeWeil.Money.payRight 7098368 _ q22 q16 q20 (@HeckeWeil.Money.payRight 7098368 _ q21 q18 q20
                    (HeckeWeil.Money.payLeaf 0 7098368 q20))))
                  have q195 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q193 (HeckeWeil.Money.payLeft _ _ _ q192 _ q194)
                  have q196 := HeckeWeil.Money.DB.rpPos _ q42 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                  have q197 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q42)
                  have q198 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q197
                  have q199 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q198
                  have q200 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q199
                  have q201 := HeckeWeil.Money.Translate.yes _ _ q200 (Param.r_eq u)
                  have q202 := HeckeWeil.Money.stepTL _ _ _ q196 (HeckeWeil.Money.flipEq _ _ q201)
                  have q203 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q6 2) q202
                  have q204 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 22 q202) (HeckeWeil.Money.DB.evenPos _ 2 q203)
                  have q205 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q204)
                  have q208 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910699919724 2415449464315848119017587485406225655616503808
                    (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))) _ (HeckeWeil.Money.payRight _ _ _ q183 _ q208)
                  let q210 := HeckeWeil.Money.scale 0 q46
                  let q211 := q210 + HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  have q212 := HeckeWeil.Money.payLeft _ _ _ (q45 + q211 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))))) _ (HeckeWeil.Money.payRight _ _ _ q190 _ q209)
                  let q213 := q112 + q23
                  let q214 := q134 + q213
                  have q215 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 q211 _ q45 q46
                    (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 q210 q47 _ q46 (@HeckeWeil.Money.payLeaf 0 2415449464315848119017587485406225655616503808 q46)))
                  have q216 := HeckeWeil.Money.payRight _ _ _ q214 _ (HeckeWeil.Money.payRight _ _ _ q191 _ q215)
                  have q217 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q214 _ q212) q216
                  have q218 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 q45 _ q211 q44
                    (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 q44))
                  let q219 := HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 649 0)) + (q183 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910699919724
                    (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                  let q220 := q190 + q219
                  have q221 := HeckeWeil.Money.payRight _ _ _ q214 _ (HeckeWeil.Money.payRight _ _ _ q220 _ q218)
                  have q230 := fun (q222 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q223 : HeckeWeil.Money.scale 10000 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q225 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q222 :);
                    have q226 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                    (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q223 :); have q229 := (fun (q224 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                    have q227 := (HeckeWeil.Money.stepTL _ _ _ q226 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q224) :);
                    (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q225 q227) :) :); (HeckeWeil.Money.refuteLe _ _ q229 :)
                  have q231 := HeckeWeil.Money.protectCut _ q230 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                  have q232 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                  have q233 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                    (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                    (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                  have q234 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q233
                  have q235 := HeckeWeil.Money.NormLemma.tr _ _ _ q234 (@HeckeWeil.Money.NormLemma.ti1' _)
                  have q236 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q235
                  have q237 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q236) (HeckeWeil.Money.NormLemma.rr q42)
                  have q238 := HeckeWeil.Money.Translate.yes _ _ q237 (Param.t_big u)
                  have q239 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q238
                  have q240 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q231 q239)
                  have q241 := HeckeWeil.Money.payLe _ _ _ _ _ _ q217 q221 (HeckeWeil.Money.flipEq _ _ q240)
                  let q242 := HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 q44
                  let q243 := q242 + q211
                  let q244 := q220 + (q243 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q245 := q214 + q244
                  have q246 := HeckeWeil.Money.payScale 1733 4096 q245 (q214 + (q220 + (q243 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)) (@HeckeWeil.Money.payRight 7098368 _ _ q214 _
                    (@HeckeWeil.Money.payRight 7098368 _ _ q220 _ (@HeckeWeil.Money.payRight 7098368 _ _ _ _ q139)))
                  have q247 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485316538368 26268814 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q247
                  have q249 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q248)
                  have q250 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payLeft _ _ _ q213 _ q249)
                  let q251 := q89 + (q83 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485342807182
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q213
                  let q252 := q251 + q244
                  have q253 := HeckeWeil.Money.payScale 1733 15158 q245 q252 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q250
                  have q254 := HeckeWeil.Money.LogConst.powBound 12 1 4096 15158 rfl
                  have q255 := HeckeWeil.Money.stepLL _ _ _ q241 (HeckeWeil.Money.payLe _ _ _ _ _ _ q246 q253 q254)
                  let q256 := q220 + (q243 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q257 := q251 + q256
                  have q258 := HeckeWeil.Money.payScale 1733 4096 q257 q252 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 7098368 _ q244 q251 _ (@HeckeWeil.Money.payRight 7098368 _ _ q220 _
                    (@HeckeWeil.Money.payRight 7098368 _ _ q243 _ q116)))
                  have q259 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485342807182 32965126 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q259
                  have q261 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q260)
                  have q262 := HeckeWeil.Money.payLeft _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q213 _ q261)
                  let q263 := q89 + (q83 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485375772308
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                  let q264 := q263 + q213
                  have q265 := HeckeWeil.Money.payScale 1733 19022 q257 (q264 + q256) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q262
                  have q266 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                  have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 _ q211 q242 _
                    (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 _ _ q210 _ (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 _)))
                  have q268 := HeckeWeil.Money.payRight _ _ _ q264 _ (HeckeWeil.Money.payRight _ _ _ q220 _ q267)
                  have q269 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 _ q48 q242 q46
                    (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 q210 q47 _ q46 (@HeckeWeil.Money.payLeaf 0 2415449464315848119017587485406225655616503808 q46)))
                  have q270 := HeckeWeil.Money.payRight _ _ _ q264 _ (HeckeWeil.Money.payRight _ _ _ q220 _ q269)
                  have q271 := HeckeWeil.Money.payLe _ _ _ _ _ _ q268 q270 (@HeckeWeil.Money.DB.logPosLe _ q42 (@Real.exp_pos _) q238)
                  have q272 := HeckeWeil.Money.payRight _ _ _ q263 _ (@HeckeWeil.Money.payLeft 7098368 _ q112 q23 q12 (@HeckeWeil.Money.payRight 7098368 q13 _ _ q12 (@HeckeWeil.Money.payLeaf 7098368 7098368 q12)))
                  let q273 := q242 + q48 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q274 := HeckeWeil.Money.payLeft _ _ _ (q220 + q273) _ q272
                  have q275 := HeckeWeil.Money.payRight _ _ _ q189 _ (HeckeWeil.Money.payLeaf 0 7098368 q34)
                  have q276 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payLeft _ _ _ q219 _ q275)
                  let q277 := q263 + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221932927340 (Real.log 1) + q13 + q23)
                  have q278 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q6 16) q202
                  have q281 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910699919724 (Real.log (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))) _ (HeckeWeil.Money.payRight _ _ _ q183 _ q281)
                  let q283 := q189 + q35
                  have q284 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payRight _ _ _ q283 _ q282)
                  have q285 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221932927340 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910699919724
                    (Real.log 1)
                  have q286 := HeckeWeil.Money.payLeft _ _ _ q23 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q285)
                  let q287 := q283 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0)) + (q183 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
                  have q288 := HeckeWeil.Money.payLeft _ _ _ (q287 + q273) _ (HeckeWeil.Money.payRight _ _ _ q263 _ q286)
                  have q289 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q298 := fun (q290 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q291 : HeckeWeil.Money.scale 10000 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q293 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q290 :);
                    have q294 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                    (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q291 :); have q297 := (fun (q292 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
                    have q295 := (HeckeWeil.Money.stepTL _ _ _ q294 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q292) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q293 q295) :) :); (HeckeWeil.Money.refuteLe _ _ q297 :)
                  have q299 := HeckeWeil.Money.protectCut _ q298 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                  have q300 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q289 _ _ _ (HeckeWeil.Money.Bridge.right 1) q231 q299
                  have q301 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q277 _ q284) q288 q300
                  have q302 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 q44
                  have q303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q302)
                  let q304 := HeckeWeil.Money.scale 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999388613920009683701263227515696208845132632847064 (Real.log 1) + q13
                  have q305 := HeckeWeil.Money.payRight _ _ _ (q263 + (q304 + q23)) _ (HeckeWeil.Money.payRight _ _ _ q287 _ q303)
                  have q306 := HeckeWeil.Money.payRight _ _ _ q304 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 q16 _ q22 q15
                    (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 q15))
                  let q307 := q287 + q49
                  have q308 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payRight _ _ _ q263 _ q306)
                  let q310 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q42)
                  have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q310) _ (HeckeWeil.Money.payLeaf 0 1 q43)
                  have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q313
                  let q315 := HeckeWeil.Money.scale 0 q43
                  have q316 := HeckeWeil.Money.payRight _ _ _ q315 _ (HeckeWeil.Money.payLeaf 1 1 q310)
                  have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q316
                  have q322 := fun (q309 : q310 = q43) (q311 : q310 ≤ q9) => have q318 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q314 q317 (HeckeWeil.Money.flipEq _ _ q309) :); have q321 := (fun (q312 : q9 < q43) =>
                    have q319 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q310 q9 q317 (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q311) (@HeckeWeil.Money.payLt 0 _ _ _ q9 q43
                    (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q314 q312) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q318 q319) :) :); (HeckeWeil.Money.refuteLt _ _ q321 :)
                  have q323 := HeckeWeil.Money.NormLemma.ticomm q42 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q324 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                  have q325 := HeckeWeil.Money.DB.logPosLe _ _ q196 (HeckeWeil.Money.flipEq _ _ q201)
                  have q326 := HeckeWeil.Money.protectCut _ q322 (HeckeWeil.Money.DB.rpLog _ _ _ q323 q324) q325
                  have q327 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q43) _ _ _ (HeckeWeil.Money.Bridge.right q9) (HeckeWeil.Money.DB.mulPP _ _ q231 q239) q326
                  have q328 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532
                    (Real.log 1)
                  let q329 := HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 q15 + q22
                  have q330 := HeckeWeil.Money.payLeft _ _ _ q329 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q328)
                  have q331 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payRight _ _ _ q263 _ q330)
                  have q332 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485375772308 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q333 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q332
                  have q334 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q333)
                  let q335 := q14 + q329
                  have q336 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payLeft _ _ _ q335 _ q334)
                  let q337 := q89 + (q83 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999697791451442112260497478713828205729051692195840
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q335
                  have q338 := HeckeWeil.Money.payScale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532 1 (q263 + q335 + q307) (q337 + q307)
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q336
                  have q339 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422566316423532 (Real.log (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))) _ (HeckeWeil.Money.payRight _ _ _ q183 _ q339)
                  have q341 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q283 _ q340)
                  have q342 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q338 (HeckeWeil.Money.payRight _ _ _ q337 _ q341)
                  have q348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                  have q352 := fun (q343 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q344 : HeckeWeil.Money.scale 10000 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q346 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q343 :);
                    have q347 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                    (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q344 :); have q351 := (fun (q345 : HeckeWeil.Money.scale 2 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q348 q345 :); have q350 := (HeckeWeil.Money.stepTT _ _ _ q346 (HeckeWeil.Money.stepTL _ _ _ q347 q349) :); (HeckeWeil.Money.crash _ q350 :) :);
                    (HeckeWeil.Money.refuteLe _ _ q351 :)
                  have q353 := HeckeWeil.Money.protectCut _ q352 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                  have q354 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                    (HeckeWeil.Money.Bridge.dyadic _ _ _ q289 1) HeckeWeil.Money.DB.onePos q353
                  have q355 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q305 q308 q327) (HeckeWeil.Money.payLt _ _ _ _ _ _ q331 q342 q354)
                  have q356 := HeckeWeil.Money.payRight _ _ _ q14 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 q16 _ q22 q15
                    (@HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 q15))
                  let q357 := q83 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188800000000000000000000000000000000000000000000000000000000006968982874540819731729911960202612970604683264
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q358 := HeckeWeil.Money.scale 0 1 + q73 + q357
                  let q359 := q283 + q184 + q49
                  have q360 := HeckeWeil.Money.payLeft _ _ _ q359 _ (HeckeWeil.Money.payRight _ _ _ q358 _ q356)
                  have q361 := HeckeWeil.Money.payLeft _ _ _ q335 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 _ q89 q357 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 _ _ q73 _
                    (@HeckeWeil.Money.payLeaf 0 2415449464315848119017587485406225655616503808 _)))
                  have q362 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q360 (HeckeWeil.Money.payLeft _ _ _ q359 _ q361)
                  have q363 := HeckeWeil.Money.payLeaf 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999697791451442112260497478713828205729051692195840 309177531432428559234251198131996883918912487424
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q363
                  have q365 := HeckeWeil.Money.payRight _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q364)
                  have q366 := HeckeWeil.Money.payLeft _ _ _ q359 _ (HeckeWeil.Money.payLeft _ _ _ q335 _ q365)
                  let q367 := q337 + q359
                  have q368 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808 128 q367 (q89 + q357 + q335 + q359) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q366
                  have q369 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q362 (HeckeWeil.Money.payNeg _ _ _ _ q368)
                  let q370 := q15 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q371 := HeckeWeil.Money.payScale 7098368 340282366920938463463374607431768211456 (q358 + q24 + q359) q367 q370 q369
                  have q372 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeaf 227147776 7098368 q9)
                  have q373 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q372)
                  have q378 := fun (q374 : 0 < q29) => have q377 := (fun (q375 : q9 ≤ 0) => have q376 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 299 0 q9) q375 :); (HeckeWeil.Money.absurdLe _ _ q376 q374 :) :);
                    (HeckeWeil.Money.refuteLe _ _ q377 :)
                  let q380 := HeckeWeil.Money.scale 1 q29
                  let q381 := HeckeWeil.Money.scale 300 q9
                  let q386 := HeckeWeil.Money.scale 0 q9
                  let q387 := HeckeWeil.Money.scale 300 q310
                  let q388 := HeckeWeil.Money.scale 300 q43 + q387
                  let q389 := q386 + q380 + q388
                  let q390 := q381 + q380
                  have q391 := HeckeWeil.Money.payScale 1 300 q389 (q390 + q388) q9 (@HeckeWeil.Money.payLeft 300 _ _ _ q9 (@HeckeWeil.Money.payLeft 300 _ q381 q380 q9 (@HeckeWeil.Money.payLeaf 0 300 q9)))
                  let q392 := HeckeWeil.Money.scale 2 q29
                  let q393 := q386 + q392
                  have q394 := HeckeWeil.Money.payScale 1 1 q389 (q393 + q388) q29 (@HeckeWeil.Money.payLeft 1 _ _ q388 q29 (@HeckeWeil.Money.payRight 1 q380 _ q386 q29 (@HeckeWeil.Money.payLeaf 1 1 q29)))
                  have q396 := HeckeWeil.Money.payLeft _ _ _ q387 _ (HeckeWeil.Money.payLeaf 0 300 q43)
                  have q397 := HeckeWeil.Money.payRight _ _ _ q315 _ (HeckeWeil.Money.payLeaf 300 300 q310)
                  have q404 := fun (q379 : q380 = q381) (q382 : q310 = q43) (q383 : q310 ≤ q9) (q384 : 0 < q43) => have q395 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q391 q394 (HeckeWeil.Money.flipEq _ _ q379) :);
                    have q398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q393 _ q396) (HeckeWeil.Money.payRight _ _ _ q393 _ q397) (HeckeWeil.Money.flipEq _ _ q382) :);
                    have q399 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q393 _ q397) (@HeckeWeil.Money.payLeft 300 q393 _ _ q9 (@HeckeWeil.Money.payLeft 300 q386 q381 q392 q9
                    (@HeckeWeil.Money.payLeaf 0 300 q9))) q383 :); have q403 := (fun (q385 : q29 ≤ 0) => have q400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q390 _ q388 q29
                    (@HeckeWeil.Money.payRight 1 q380 q392 q381 q29 (@HeckeWeil.Money.payLeaf 1 1 q29))) (@HeckeWeil.Money.payZero 1 _) q385 :); have q401 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 299 _ _ _ _ q43
                    (@HeckeWeil.Money.payZero 300 _) (@HeckeWeil.Money.payRight 300 _ q388 _ q43 q396) q384) q400 :); have q402 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q395 q398)
                    (HeckeWeil.Money.stepLT _ _ _ q399 q401) :); (HeckeWeil.Money.crash _ q402 :) :); (HeckeWeil.Money.refuteLe _ _ q403 :)
                  have q405 := HeckeWeil.Money.protectCut _ q404 (HeckeWeil.Money.DB.mulScale 299 0 q9) (HeckeWeil.Money.DB.rpLog _ _ _ q323 q324) q325 (HeckeWeil.Money.DB.mulPP _ _ q231 q239)
                  have q406 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q9) 128 (HeckeWeil.Money.protectCut _ q378 q405)
                  have q407 := HeckeWeil.Money.payLe _ _ _ _ _ _ q371 (HeckeWeil.Money.payLeft _ _ _ q359 _ q373) q406
                  have q408 := HeckeWeil.Money.payLeaf 69689828745408197317299119602026129706188800000000000000000000000000000000000000000000000000000000006968982874540819731729911960202612970604683264 14196736 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q409 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q408
                  let q410 := HeckeWeil.Money.scale 0 1 + q10
                  have q411 := HeckeWeil.Money.payRight _ _ _ q410 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q409)
                  let q412 := q283 + q40 + q49
                  have q413 := HeckeWeil.Money.payLeft _ _ _ q412 _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q411)
                  let q414 := q410 + q357 + q24
                  let q415 := q410 + (q83 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 69689828745408197317299119602026129706188800000000000000000000000000000000000000000000000000000000006968982874540819731729911960202612970618880000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q24
                  have q416 := HeckeWeil.Money.payScale 7098368 2 (q414 + q412) (q415 + q412) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q413
                  have q417 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payLeaf 0 7098368 q27)
                  have q418 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q40 _ q417)
                  have q419 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q416 (HeckeWeil.Money.payRight _ _ _ q415 _ q418)
                  have q424 := fun (q420 : 0 < q33) => have q423 := (fun (q421 : q32 ≤ 0) => have q422 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 649 0 q32) q421 :); (HeckeWeil.Money.absurdLe _ _ q422 q420 :) :);
                    (HeckeWeil.Money.refuteLe _ _ q423 :)
                  let q427 := HeckeWeil.Money.scale 5 q9
                  let q430 := HeckeWeil.Money.scale 1 q30
                  let q431 := HeckeWeil.Money.scale 2 q7
                  let q437 := HeckeWeil.Money.scale 4 q26
                  let q438 := HeckeWeil.Money.scale 90 q29
                  have q439 := HeckeWeil.Money.payRight _ _ _ q438 _ (HeckeWeil.Money.payLeaf 0 120 q7)
                  let q440 := HeckeWeil.Money.scale 600 q9
                  let q441 := HeckeWeil.Money.scale 60 q30
                  let q442 := HeckeWeil.Money.scale 60 q31
                  let q443 := q441 + q442
                  let q444 := HeckeWeil.Money.scale 60 q26
                  let q445 := HeckeWeil.Money.scale 60 q32
                  let q446 := q444 + q445
                  let q447 := q443 + q446
                  have q448 := HeckeWeil.Money.payLeft _ _ _ q447 _ (HeckeWeil.Money.payRight _ _ _ q440 _ q439)
                  let q449 := q438 + q52
                  let q450 := q440 + q449 + q447
                  let q451 := HeckeWeil.Money.scale 1200 q9 + q449 + q447
                  have q452 := HeckeWeil.Money.payScale 120 5 q450 q451 q9 (@HeckeWeil.Money.payLeft 600 _ _ q447 q9 (@HeckeWeil.Money.payLeft 600 q440 _ _ q9 (@HeckeWeil.Money.payLeaf 600 600 q9)))
                  have q454 := HeckeWeil.Money.payScale 2 300 q450 q451 q9 (@HeckeWeil.Money.payLeft 600 _ _ q447 q9 (@HeckeWeil.Money.payLeft 600 q440 _ q449 q9 (@HeckeWeil.Money.payLeaf 600 600 q9)))
                  have q455 := HeckeWeil.Money.payLeft _ _ _ q447 _ (@HeckeWeil.Money.payRight 2 q449 _ q440 q29 (@HeckeWeil.Money.payLeft 2 q438 _ q52 q29 (@HeckeWeil.Money.payLeaf 90 2 q29)))
                  let q456 := HeckeWeil.Money.scale 92 q29
                  let q457 := q440 + (q456 + q52)
                  let q458 := q457 + q447
                  have q460 := HeckeWeil.Money.payRight _ _ _ q457 _ (@HeckeWeil.Money.payLeft 60 _ q443 q446 q30 (@HeckeWeil.Money.payLeft 60 _ q441 q442 q30 (@HeckeWeil.Money.payLeaf 0 60 q30)))
                  let q461 := HeckeWeil.Money.scale 0 q30
                  let q462 := q461 + q442 + q446
                  let q463 := q457 + q462
                  let q464 := HeckeWeil.Money.scale 120 q7
                  let q465 := q440 + (q456 + q464)
                  have q466 := HeckeWeil.Money.payScale 60 2 q463 (q465 + q462) q7 (@HeckeWeil.Money.payLeft 120 q457 _ q462 q7 (@HeckeWeil.Money.payRight 120 _ _ q440 q7 (@HeckeWeil.Money.payRight 120 q52 _ q456 q7
                    (HeckeWeil.Money.payLeaf 0 120 q7))))
                  have q468 := HeckeWeil.Money.payRight _ _ _ q465 _ (@HeckeWeil.Money.payLeft 60 _ _ q446 q31 (@HeckeWeil.Money.payRight 60 _ q442 q461 q31 (@HeckeWeil.Money.payLeaf 0 60 q31)))
                  let q469 := HeckeWeil.Money.scale 0 q31
                  let q470 := q461 + q469
                  have q471 := HeckeWeil.Money.payLeft _ _ _ (q470 + q446) _ (@HeckeWeil.Money.payRight 60 _ _ q440 q29 (@HeckeWeil.Money.payLeft 60 q456 _ q464 q29 (@HeckeWeil.Money.payLeaf 92 60 q29)))
                  have q472 := HeckeWeil.Money.payLeft _ _ _ q469 _ (HeckeWeil.Money.payLeaf 0 60 q30)
                  let q473 := q441 + q469
                  have q474 := HeckeWeil.Money.payLeft 60 q470 q473 q446 q30 q472
                  let q475 := q440 + (HeckeWeil.Money.scale 152 q29 + q464)
                  have q476 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q471 (HeckeWeil.Money.payRight _ _ _ q475 _ q474)
                  have q479 := HeckeWeil.Money.payRight _ _ _ q473 _ (@HeckeWeil.Money.payRight 60 _ q445 q444 q32 (@HeckeWeil.Money.payLeaf 0 60 q32))
                  have q480 := HeckeWeil.Money.payRight _ _ _ q441 _ (HeckeWeil.Money.payLeaf 0 60 q31)
                  let q481 := HeckeWeil.Money.scale 0 q32
                  have q482 := HeckeWeil.Money.payLeft 60 q473 q443 (q444 + q481) q31 q480
                  have q483 := HeckeWeil.Money.payLeft _ _ _ q481 _ (HeckeWeil.Money.payLeaf 60 60 q26)
                  have q484 := HeckeWeil.Money.payRight _ _ _ q475 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q483)
                  have q485 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q475 _ q482) q484
                  let q487 := HeckeWeil.Money.scale 120 q26
                  let q488 := q443 + (q487 + q481)
                  have q489 := HeckeWeil.Money.payLeft _ _ _ q488 _ (@HeckeWeil.Money.payRight 90 _ _ q440 q29 (@HeckeWeil.Money.payLeft 90 _ _ q464 q29 (@HeckeWeil.Money.payLeaf 62 90 q29)))
                  let q490 := HeckeWeil.Money.scale 62 q29
                  let q491 := q490 + q464
                  let q492 := q440 + q491
                  have q493 := HeckeWeil.Money.payScale 45 2 (q492 + q488) (q475 + q488) q29 q489
                  have q494 := HeckeWeil.Money.payRight _ _ _ q492 _ (@HeckeWeil.Money.payRight 45 _ _ q443 q32 (@HeckeWeil.Money.payRight 45 q481 _ q487 q32 (@HeckeWeil.Money.payLeaf 0 45 q32)))
                  let q496 := HeckeWeil.Money.scale 45 q32
                  have q497 := HeckeWeil.Money.payScale 15 4 (q492 + (q443 + (q444 + q496))) (q492 + (q443 + (q487 + q496))) q26 (@HeckeWeil.Money.payRight 60 _ _ q492 q26 (@HeckeWeil.Money.payRight 60 _ _ q443 q26
                    (@HeckeWeil.Money.payLeft 60 q444 q487 _ q26 (HeckeWeil.Money.payLeaf 60 60 q26))))
                  have q498 := HeckeWeil.Money.payRight _ _ _ q492 _ (@HeckeWeil.Money.payRight 15 _ q446 q443 q32 (@HeckeWeil.Money.payRight 15 q496 q445 q444 q32 (@HeckeWeil.Money.payLeaf 45 15 q32)))
                  have q499 := HeckeWeil.Money.payLeft _ _ _ q447 _ (@HeckeWeil.Money.payRight 28 q491 _ q440 q29 (@HeckeWeil.Money.payLeft 28 q490 q438 q464 q29 (@HeckeWeil.Money.payLeaf 62 28 q29)))
                  have q504 := fun (q426 : q7 = q427) (q428 : q380 = q381) (q429 : q430 = q431) (q432 : q31 = q31) (q433 : q32 = q32) (q434 : q392 ≤ q32) (q435 : 0 ≤ q29) => have q453 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q448 q452
                    (HeckeWeil.Money.weakenEq _ _ q426) :); have q459 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q454 (HeckeWeil.Money.payScale 2 1 q450 q458 q29 q455) (HeckeWeil.Money.flipEq _ _ q428) :);
                    have q467 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payScale 60 1 q463 q458 q30 q460) q466 (HeckeWeil.Money.weakenEq _ _ q429) :); have q477 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q468 q476
                    (HeckeWeil.Money.weakenEq _ _ q432) :); have q478 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q453 q459) (HeckeWeil.Money.stepLL _ _ _ q467 q477) :); have q486 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (HeckeWeil.Money.payRight _ _ _ q475 _ q479) q485 (HeckeWeil.Money.weakenEq _ _ q433) :); have q495 := (HeckeWeil.Money.stepLL _ _ _ q486 (HeckeWeil.Money.payLe _ _ _ _ _ _ q493 q494 q434) :);
                    have q500 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 28 _) q499 q435 :); have q503 := (fun (q436 : q437 < q32) => have q501 := (HeckeWeil.Money.stepTL _ _ _
                    (HeckeWeil.Money.payLt _ _ _ _ _ _ q497 q498 q436) q500 :); have q502 := (HeckeWeil.Money.stepLT _ _ _ q478 (HeckeWeil.Money.stepLT _ _ _ q495 q501) :); (HeckeWeil.Money.crash _ q502 :) :);
                    (HeckeWeil.Money.refuteLt _ _ q503 :)
                  let q511 := Real.log q29
                  have q533 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 1) _
                    (HeckeWeil.Money.payLeaf 156164096 70983680 q9)
                  let q534 := q83 + (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1115037259926531157076785913632418075298918400000000000000000000000000000000000000000000000000000000111503725992653115707678591363241807529902080000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q535 := HeckeWeil.Money.scale 77294382858107139808562799532999220979728121856 q15
                  let q536 := HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 (Real.log 1) + q535
                  let q537 := HeckeWeil.Money.scale 7098368 q511
                  let q538 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q18
                  let q539 := q537 + q538
                  let q540 := q536 + q539
                  have q541 := HeckeWeil.Money.payLeft _ _ _ q540 _ (HeckeWeil.Money.payLeft _ _ _ q534 _ q533)
                  let q542 := q21 + q28
                  let q543 := HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488 q44
                  let q544 := HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 (Real.log (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))) + q543
                  let q545 := q38 + q544
                  let q546 := q542 + q545
                  let q547 := HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488 q46
                  let q548 := q547 + HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
                  let q549 := q546 + q548
                  let q550 := HeckeWeil.Money.scale 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 1 + HeckeWeil.Money.scale 156164096 q9
                  let q551 := HeckeWeil.Money.scale 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 1 + q73 + q534 + q540
                  have q552 := HeckeWeil.Money.payScale 14196736 5 (q550 + q534 + q540 + q549) (q551 + q549) q9 (HeckeWeil.Money.payLeft _ _ _ q549 _ q541)
                  have q553 := HeckeWeil.Money.payLeft _ _ _ q540 _ (@HeckeWeil.Money.payRight 14196736 q534 _ q550 q7 (@HeckeWeil.Money.payLeft 14196736 q83 _ _ q7 (@HeckeWeil.Money.payLeaf 14196736 14196736 q7)))
                  have q555 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 1) _
                    (HeckeWeil.Money.payLeaf 0 156164096 q9)
                  let q556 := HeckeWeil.Money.scale 28393472 q7 + (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1115037259926531157076785913632418075298918400000000000000000000000000000000000000000000000000000000111503725992653115707678591363241807529902080000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q557 := HeckeWeil.Money.payLeft _ _ _ q540 _ (HeckeWeil.Money.payLeft _ _ _ q556 _ q555)
                  let q558 := HeckeWeil.Money.scale 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 1 + q386
                  let q559 := q558 + q556
                  have q560 := HeckeWeil.Money.payScale 7098368 22 (q559 + q540 + q549) (q550 + q556 + q540 + q549) q9 (HeckeWeil.Money.payLeft _ _ _ q549 _ q557)
                  have q561 := HeckeWeil.Money.payRight _ _ _ q536 _ (@HeckeWeil.Money.payRight 7098368 q538 _ q537 q17 (@HeckeWeil.Money.payRight 7098368 q18 _ _ q17 (@HeckeWeil.Money.payLeaf 7098368 7098368 q17)))
                  have q562 := HeckeWeil.Money.payLeft _ _ _ q549 _ (HeckeWeil.Money.payRight _ _ _ q559 _ q561)
                  have q564 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1115037259926531157076785913632418075298918400000000000000000000000000000000000000000000000000000000111503725992653115707678591363241807529902080000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 14196736 14196736 q7)
                  let q565 := HeckeWeil.Money.scale 14196736 q17
                  let q566 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q565
                  let q567 := q537 + q566
                  let q568 := q536 + q567
                  have q569 := HeckeWeil.Money.payLeft _ _ _ q568 _ (HeckeWeil.Money.payRight _ _ _ q558 _ q564)
                  let q570 := q558 + q534
                  let q571 := q570 + q568
                  have q572 := HeckeWeil.Money.payScale 7098368 2 (q571 + q549) (q559 + q568 + q549) q7 (HeckeWeil.Money.payLeft _ _ _ q549 _ q569)
                  have q573 := HeckeWeil.Money.payLeft _ _ _ q548 _ (@HeckeWeil.Money.payLeft 7098368 q542 _ q545 q20 (@HeckeWeil.Money.payLeft 7098368 q21 _ q28 q20 (@HeckeWeil.Money.payLeaf 7098368 7098368 q20)))
                  have q575 := HeckeWeil.Money.payLeft _ _ _ q568 _
                    (@HeckeWeil.Money.payLeft 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q558 q534 _
                    (@HeckeWeil.Money.payLeft 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q386 _
                    (@HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979728121856 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                  let q576 := HeckeWeil.Money.scale 14196736 q20 + q28 + q545
                  let q577 := q576 + q548
                  let q578 := HeckeWeil.Money.scale 77294382858107139808562799532999220979728121856 1 + q386
                  let q579 := q578 + q534
                  let q580 := q579 + q568
                  let q581 := q580 + q577
                  have q582 := HeckeWeil.Money.payScale 77294382858107139808562799532999220979721023488 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q581 (q571 + q577) 1
                    (HeckeWeil.Money.payLeft _ _ _ q577 _ q575)
                  have q583 := HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979721023488 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                  have q584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1115037259926531157076785913632418075298918400000000000000000000000000000000000000000000000000000000111503725992653115707678591363241807529902080000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q583
                  have q585 := HeckeWeil.Money.payRight _ _ _ q578 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q584)
                  have q586 := HeckeWeil.Money.payLeft _ _ _ q577 _ (HeckeWeil.Money.payLeft _ _ _ q568 _ q585)
                  have q587 := HeckeWeil.Money.payScale 77294382858107139808562799532999220979721023488 1 q581 (q578 + (q83 + (HeckeWeil.Money.scale 154588765716214279617125599065998441959442046976
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1115037259926531157076785913632418075298918400000000000000000000000000000000000000000000000000000000111503725992653115707678591363241807529902080000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q568 + q577) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q586
                  have q589 := HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979721023488 77294382858107139808562799532999220979721023488 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  have q590 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ (HeckeWeil.Money.payRight _ _ _ q547 _ q589)
                  have q591 := HeckeWeil.Money.payRight _ _ _ q580 _ (HeckeWeil.Money.payRight _ _ _ q576 _ q590)
                  have q595 := HeckeWeil.Money.payLeaf 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 77294382858107139808562799532999220979721023488
                    (Real.log 1)
                  have q596 := HeckeWeil.Money.payLeft _ _ _ q567 _ (HeckeWeil.Money.payLeft _ _ _ q535 _ q595)
                  let q597 := q547 + HeckeWeil.Money.scale 154588765716214279617125599065998441959442046976 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  let q598 := q576 + (q597 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
                  have q599 := HeckeWeil.Money.payLeft _ _ _ q598 _ (HeckeWeil.Money.payRight _ _ _ q579 _ q596)
                  have q601 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))
                  let q602 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q565
                  have q603 := HeckeWeil.Money.payRight 7098368 q602 q566 q537 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) (HeckeWeil.Money.payLeft _ _ _ q565 _ q601)
                  let q604 := HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990295117103013046360020203050672340743104357993321 (Real.log 1) + q535
                  have q605 := HeckeWeil.Money.payRight _ _ _ q579 _ (HeckeWeil.Money.payRight _ _ _ q604 _ q603)
                  have q606 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q115
                  have q607 := HeckeWeil.Money.payRight _ _ _ q576 _ (HeckeWeil.Money.payRight _ _ _ q597 _ q606)
                  let q608 := q604 + (q537 + q602)
                  let q609 := q579 + q608
                  let q610 := q576 + (q597 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
                  let q611 := q609 + q610
                  have q612 := HeckeWeil.Money.payScale 7098368 1 (q609 + q598) q611 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q609 _ q607)
                  have q613 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))
                  have q614 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q613
                  have q615 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q614
                  have q616 := HeckeWeil.Money.payRight _ _ _ q576 _ (HeckeWeil.Money.payRight _ _ _ q597 _ q615)
                  have q617 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q612 (HeckeWeil.Money.payRight _ _ _ q609 _ q616)
                  have q619 := HeckeWeil.Money.payLeaf 1115037259926531157076785913632418075298918400000000000000000000000000000000000000000000000000000000111503725992653115707678591363241807529902080000 14196736 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q620 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q619
                  have q621 := HeckeWeil.Money.payRight _ _ _ q578 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q620)
                  have q622 := HeckeWeil.Money.payLeft _ _ _ q610 _ (HeckeWeil.Money.payLeft _ _ _ q608 _ q621)
                  let q623 := q578 + (q83 + (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1115037259926531157076785913632418075298918400000000000000000000000000000000000000000000000000000000111503725992653115707678591363241807529916276736
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                  let q624 := q623 + q608
                  have q625 := HeckeWeil.Money.payScale 7098368 2 q611 (q624 + q610) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q622
                  have q626 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
                  have q627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))) _ q626
                  have q628 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q627
                  have q629 := HeckeWeil.Money.payRight _ _ _ q576 _ (HeckeWeil.Money.payRight _ _ _ q597 _ q628)
                  have q630 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q625 (HeckeWeil.Money.payRight _ _ _ q624 _ q629)
                  have q632 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))) _ (HeckeWeil.Money.payLeaf 7098368 7098368 q17)
                  let q633 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q18
                  have q634 := HeckeWeil.Money.payRight 7098368 q633 q602 q537 q17 q632
                  have q635 := HeckeWeil.Money.payRight _ _ _ q623 _ (HeckeWeil.Money.payRight _ _ _ q604 _ q634)
                  let q636 := q597 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 14196736 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 2 0))))
                  have q637 := HeckeWeil.Money.payLeft _ _ _ (q546 + q636) _ q635
                  have q638 := HeckeWeil.Money.payLeft _ _ _ q636 _ (@HeckeWeil.Money.payLeft 7098368 q542 _ q545 q20 (@HeckeWeil.Money.payLeft 7098368 q21 _ q28 q20 (@HeckeWeil.Money.payLeaf 7098368 7098368 q20)))
                  have q639 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q637 (HeckeWeil.Money.payRight _ _ _ q624 _ q638)
                  have q640 := HeckeWeil.Money.payLeft _ _ _ q636 _ (@HeckeWeil.Money.payLeft 7098368 q542 _ q545 q27 (@HeckeWeil.Money.payRight 7098368 q28 _ q21 q27 (@HeckeWeil.Money.payLeaf 7098368 7098368 q27)))
                  let q641 := q623 + (q604 + (q537 + q633))
                  let q643 := q21 + HeckeWeil.Money.scale 14196736 q27
                  have q644 := HeckeWeil.Money.payRight _ _ _ q643 _ (@HeckeWeil.Money.payRight 77294382858107139808562799532999220979721023488 _ q544 q38 _
                    (@HeckeWeil.Money.payLeft 77294382858107139808562799532999220979721023488 _ _ q543 _
                    (@HeckeWeil.Money.payLeaf 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345 77294382858107139808562799532999220979721023488 _)))
                  let q645 := q210 + HeckeWeil.Money.scale 154588765716214279617125599065998441959442046976 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  let q646 := q645 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 14196736 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 2 0))))
                  have q647 := HeckeWeil.Money.payRight _ _ _ q641 _ (HeckeWeil.Money.payLeft _ _ _ q646 _ q644)
                  have q648 := HeckeWeil.Money.payLeaf 0 77294382858107139808562799532999220979721023488 q46
                  have q649 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 154588765716214279617125599065998441959442046976 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q648
                  have q650 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ q649
                  have q651 := HeckeWeil.Money.payRight _ _ _ (q643 + q545) _ q650
                  have q652 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q647 (HeckeWeil.Money.payRight _ _ _ q641 _ q651)
                  have q653 := HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979721023488 77294382858107139808562799532999220979721023488 q44
                  have q654 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345
                    (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q653
                  have q655 := HeckeWeil.Money.payRight _ _ _ q643 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q654)
                  have q656 := HeckeWeil.Money.payRight _ _ _ q641 _ (HeckeWeil.Money.payLeft _ _ _ q646 _ q655)
                  have q660 := HeckeWeil.Money.payLeft _ _ _ q633 _ (HeckeWeil.Money.payLeaf 0 7098368 q511)
                  have q661 := HeckeWeil.Money.payRight _ _ _ q623 _ (HeckeWeil.Money.payRight _ _ _ q604 _ q660)
                  let q662 := HeckeWeil.Money.scale 154588765716214279617125599065998441959442046976 q44
                  let q663 := HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345 (Real.log (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))) + q662
                  let q664 := q643 + (q38 + q663)
                  let q665 := q664 + q646
                  let q666 := HeckeWeil.Money.scale 0 q511
                  have q667 := HeckeWeil.Money.payRight _ _ _ q666 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q601)
                  have q668 := HeckeWeil.Money.payRight _ _ _ q623 _ (HeckeWeil.Money.payRight _ _ _ q604 _ q667)
                  have q669 := HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979728121856 7098368 q15
                  have q670 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990295117103013046360020203050672340743104357993321
                    (Real.log 1)) _ q669
                  let q671 := q666 + q538
                  have q672 := HeckeWeil.Money.payRight _ _ _ q623 _ (HeckeWeil.Money.payLeft _ _ _ q671 _ q670)
                  have q673 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q665 _ q668) (HeckeWeil.Money.payLeft _ _ _ q665 _ q672)
                  have q675 := HeckeWeil.Money.payLeaf 14196736 1115037259926531157076785913632418075298918400000000000000000000000000000000000000000000000000000000111503725992653115707678591363241807529902080000 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q676 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q675
                  have q677 := HeckeWeil.Money.payRight _ _ _ q578 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q676)
                  let q678 := HeckeWeil.Money.scale 77294382858107139808562799532999220979735220224 q15
                  let q679 := HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990295117103013046360020203050672340743104357993321 (Real.log 1) + q678
                  let q680 := q679 + q671
                  have q681 := HeckeWeil.Money.payLeft _ _ _ q665 _ (HeckeWeil.Money.payLeft _ _ _ q680 _ q677)
                  let q682 := q83 + (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q683 := q578 + q682 + q680 + q665
                  have q684 := HeckeWeil.Money.payScale 111503725992653115707678591363241807529891840000000000000000000000000000000000000000000000000000000011150372599265311570767859136324180752990208 10000 q683 (q623 + q680 + q665)
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q681
                  have q685 := HeckeWeil.Money.payLeft _ _ _ q680 _
                    (@HeckeWeil.Money.payLeft 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 q578 _ q682 _
                    (@HeckeWeil.Money.payLeft 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 _ _ q386 _
                    (@HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979728121856 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 _)))
                  let q686 := HeckeWeil.Money.scale 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000154588765716214279617125599065998441959456243712 1 + q386
                  let q687 := q686 + q682 + q680
                  let q688 := q687 + q665
                  have q689 := HeckeWeil.Money.payScale 111503725992653115707678591363241807529891840000000000000000000000000000000000000000000000000000000011150372599265311570767859136324180752990208 6932 q683 q688 1
                    (HeckeWeil.Money.payLeft _ _ _ q665 _ q685)
                  let q691 := q664 + (q645 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
                  let q692 := q687 + q691
                  have q693 := HeckeWeil.Money.payScale 1733 4096 q692 q688 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (@HeckeWeil.Money.payRight 7098368 _ q665 q687 _ (@HeckeWeil.Money.payRight 7098368 _ q646 q664 _
                    (@HeckeWeil.Money.payRight 7098368 _ _ q645 _ q628)))
                  have q694 := HeckeWeil.Money.payLeaf 14196736 11252369 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q695 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q694
                  have q696 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q695)
                  have q697 := HeckeWeil.Money.payLeft _ _ _ q691 _ (HeckeWeil.Money.payLeft _ _ _ q680 _ q696)
                  let q698 := q686 + (q83 + (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25449105 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)))) + q680
                  let q699 := q698 + q691
                  have q700 := HeckeWeil.Money.payScale 1733 6493 q692 q699 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q697
                  let q701 := q664 + (q645 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
                  let q702 := q698 + q701
                  have q703 := HeckeWeil.Money.payScale 1733 4096 q702 q699 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 7098368 _ q691 q698 _ (@HeckeWeil.Money.payRight 7098368 _ _ q664 _
                    (@HeckeWeil.Money.payRight 7098368 _ _ q645 _ q606)))
                  have q704 := HeckeWeil.Money.payLeaf 25449105 32965126 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q705 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q704
                  have q706 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q705)
                  have q707 := HeckeWeil.Money.payLeft _ _ _ q701 _ (HeckeWeil.Money.payLeft _ _ _ q680 _ q706)
                  let q708 := q686 + (q83 + (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 58414231 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)))) + q680
                  have q709 := HeckeWeil.Money.payScale 1733 19022 q702 (q708 + q701) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q707
                  have q710 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ (HeckeWeil.Money.payRight _ _ _ q210 _ q589)
                  have q711 := HeckeWeil.Money.payRight _ _ _ q708 _ (HeckeWeil.Money.payRight _ _ _ q664 _ q710)
                  have q712 := HeckeWeil.Money.payRight _ _ _ q708 _ (@HeckeWeil.Money.payRight 77294382858107139808562799532999220979721023488 _ q548 q664 q46
                    (@HeckeWeil.Money.payLeft 77294382858107139808562799532999220979721023488 _ _ _ q46 (@HeckeWeil.Money.payLeft 77294382858107139808562799532999220979721023488 q210 q547 _ q46 q648)))
                  have q715 := HeckeWeil.Money.payLeft _ _ _ q548 _ (@HeckeWeil.Money.payRight 7098368 _ _ q643 q37 (@HeckeWeil.Money.payLeft 7098368 _ q38 q663 q37 (@HeckeWeil.Money.payLeaf 0 7098368 q37)))
                  have q716 := HeckeWeil.Money.payLeaf 58414231 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q717 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q716
                  have q718 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q717)
                  let q719 := HeckeWeil.Money.scale 0 q37
                  let q720 := q643 + (q719 + q663) + q548
                  have q721 := HeckeWeil.Money.payLeft _ _ _ q720 _ (HeckeWeil.Money.payLeft _ _ _ q680 _ q718)
                  let q722 := q686 + (q83 + (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 65512599 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                  have q723 := HeckeWeil.Money.payScale 7098368 1 (q708 + q720) (q722 + q680 + q720) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q721
                  have q724 := HeckeWeil.Money.payLeft _ _ _ q720 _ (@HeckeWeil.Money.payRight 7098368 q680 _ q722 q511 (@HeckeWeil.Money.payRight 7098368 q671 q539 q679 q511 (@HeckeWeil.Money.payLeft 7098368 q666 q537 q538 q511
                    (HeckeWeil.Money.payLeaf 0 7098368 q511))))
                  have q726 := HeckeWeil.Money.payRight _ _ _ q643 _
                    (@HeckeWeil.Money.payRight 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345 _ q663 q719 _
                    (@HeckeWeil.Money.payLeft 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345 _ _ q662 _
                    (@HeckeWeil.Money.payLeaf 0 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345 _)))
                  have q727 := HeckeWeil.Money.payRight _ _ _ (q722 + (q679 + q539)) _ (HeckeWeil.Money.payLeft _ _ _ q548 _ q726)
                  have q728 := HeckeWeil.Money.payRight _ _ _ q722 _
                    (@HeckeWeil.Money.payLeft 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345 q679 _ q539 _
                    (@HeckeWeil.Money.payLeft 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345 _ _ q678 _
                    (@HeckeWeil.Money.payLeaf 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990295117103013046360020203050672340743104357993321 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990140528337296832080403077451606342301144915946345 _)))
                  have q729 := HeckeWeil.Money.payLeft _ _ _ (q643 + (q719 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q662)) + q548) _ q728
                  have q730 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q653
                  have q731 := HeckeWeil.Money.payRight _ _ _ q643 _ (HeckeWeil.Money.payRight _ _ _ q719 _ q730)
                  have q732 := HeckeWeil.Money.payRight _ _ _
                    (q722 + (HeckeWeil.Money.scale 2230074519853062314153571827264836150597836799999999999999999999999999999999999999999999999999999980435645440309878440423280502278683044249273939666 (Real.log 1) + q678 + q539)) _
                    (HeckeWeil.Money.payLeft _ _ _ q548 _ q731)
                  have q733 := HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979735220224 77294382858107139808562799532999220979721023488 q15
                  have q734 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2230074519853062314153571827264836150597836799999999999999999999999999999999999999999999999999999980435645440309878440423280502278683044249273939666
                    (Real.log 1)) _ q733
                  have q735 := HeckeWeil.Money.payRight _ _ _ q722 _ (HeckeWeil.Money.payLeft _ _ _ q539 _ q734)
                  let q736 := q643 + (q719 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q543)) + q548
                  have q739 := HeckeWeil.Money.payLeaf 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833
                    (Real.log 1)
                  let q740 := HeckeWeil.Money.scale 154588765716214279617125599065998441959456243712 q15
                  have q741 := HeckeWeil.Money.payLeft _ _ _ q539 _ (HeckeWeil.Money.payLeft _ _ _ q740 _ q739)
                  have q742 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payRight _ _ _ q722 _ q741)
                  have q743 := HeckeWeil.Money.payLeaf 65512599 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q744 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q743
                  have q745 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q744)
                  let q746 := HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 (Real.log 1) + q740 + q539
                  have q747 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q746 _ q745)
                  let q748 := q686 + (q83 + (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124702482432
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q746
                  have q749 := HeckeWeil.Money.payScale 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 1 (q722 + q746 + q736)
                    (q748 + q736) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q747
                  have q750 := HeckeWeil.Money.payRight _ _ _ q643 _
                    (@HeckeWeil.Money.payRight 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 _ q544 q719 _
                    (@HeckeWeil.Money.payLeft 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 _ _ q543 _
                    (@HeckeWeil.Money.payLeaf 0 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124636969833 _)))
                  have q751 := HeckeWeil.Money.payRight _ _ _ q748 _ (HeckeWeil.Money.payLeft _ _ _ q548 _ q750)
                  have q753 := HeckeWeil.Money.payRight _ _ _ q570 _ (@HeckeWeil.Money.payLeft 77294382858107139808562799532999220979728121856 q536 _ q539 q15
                    (@HeckeWeil.Money.payRight 77294382858107139808562799532999220979728121856 q535 q740 _ q15 (@HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979728121856 77294382858107139808562799532999220979728121856 q15)))
                  let q754 := q719 + q544
                  let q755 := q643 + q754
                  let q756 := q755 + q548
                  have q757 := HeckeWeil.Money.payLeaf 772943828581071398085627995329992209797210234880000000000000000000000000000000000000000000000000000077294382858107139808562799532999220979728121856 77294382858107139808562799532999220979728121856 1
                  have q758 := HeckeWeil.Money.payLeft _ _ _ q534 _ (HeckeWeil.Money.payLeft _ _ _ q386 _ q757)
                  have q759 := HeckeWeil.Money.payLeft _ _ _ q756 _ (HeckeWeil.Money.payLeft _ _ _ q746 _ q758)
                  have q760 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q756 _ q753) q759
                  have q761 := HeckeWeil.Money.payLeaf 1115037259926531157076785913632418075298918399999999999999999999999999999999999999999999999999999990217822720154939220211640251139341522124702482432 9893681005837713895496038340223900285405199597568
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q762 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77294382858107139808562799532999220979721023488
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q761
                  have q763 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q762)
                  have q764 := HeckeWeil.Money.payLeft _ _ _ q756 _ (HeckeWeil.Money.payLeft _ _ _ q746 _ q763)
                  let q765 := q748 + q756
                  have q766 := HeckeWeil.Money.payScale 77294382858107139808562799532999220979728121856 128 q765 (q686 + q534 + q746 + q756) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q764
                  have q767 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q760 (HeckeWeil.Money.payNeg _ _ _ _ q766)
                  have q768 := HeckeWeil.Money.payScale 227147776 340282366920938463463374607431768211456 (q570 + q540 + q756) q765 q370 q767
                  have q769 := HeckeWeil.Money.payLeft _ _ _ q540 _ (@HeckeWeil.Money.payLeft 227147776 q558 _ q534 q9 (@HeckeWeil.Money.payRight 227147776 q386 q73 _ q9 (@HeckeWeil.Money.payLeaf 0 227147776 q9)))
                  have q771 := HeckeWeil.Money.payLeft _ _ _ q754 _ (@HeckeWeil.Money.payRight 7098368 q28 _ q21 q27 (@HeckeWeil.Money.payLeaf 7098368 7098368 q27))
                  let q772 := q542 + q754
                  have q773 := HeckeWeil.Money.payLeft 7098368 q772 q755 q548 q27 q771
                  have q774 := HeckeWeil.Money.payLeft _ _ _ q544 _ (HeckeWeil.Money.payLeaf 0 7098368 q37)
                  have q775 := HeckeWeil.Money.payLeft 7098368 q772 q546 q548 q37 (HeckeWeil.Money.payRight _ _ _ q542 _ q774)
                  have q783 := fun (q505 : q7 = q427 → q380 = q381 → q430 = q431 → q31 = q31 → q32 = q32 → 0 < q26 → q32 < q392 → q26 < q32) (q506 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q370 ≤ q9)
                    (q507 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q508 : q44 ≤ q15) (q509 : Real.log (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q510 : q511 = Real.log (HeckeWeil.Money.NormLemma.qp 299 0) + q15) (q512 : q44 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q46) (q513 : q27 = q17 + q20)
                    (q514 : 0 < q26) (q515 : 0 < q32) (q516 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q46)
                    (q517 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q518 : HeckeWeil.Money.scale 4096 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q519 : Real.log (HeckeWeil.Money.NormLemma.qp 11 0) = HeckeWeil.Money.scale 2 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (q520 : Real.log (HeckeWeil.Money.NormLemma.qp 299 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                    (HeckeWeil.Money.NormLemma.qp 11 0)) (q521 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q522 : Real.log 1 = 0) (q523 : Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                    (q524 : HeckeWeil.Money.scale 1
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                    (q525 : q32 = q32) (q526 : q20 = q431) (q527 : q17 = HeckeWeil.Money.scale 22 q9) (q528 : q31 = q31) (q529 : q430 = q431) (q530 : q380 = q381) (q531 : q7 = q427) => have q554 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q552
                    (HeckeWeil.Money.payLeft _ _ _ q549 _ q553) (HeckeWeil.Money.flipEq _ _ q531) :); have q563 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q560 q562 (HeckeWeil.Money.flipEq _ _ q527) :);
                    have q574 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q572 (HeckeWeil.Money.payRight _ _ _ q571 _ q573) (HeckeWeil.Money.flipEq _ _ q526) :); have q588 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q582 q587
                    (@HeckeWeil.Money.flipEq _ _ q524) :); have q592 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q586 q591 (@HeckeWeil.Money.flipEq _ _ q523) :); have q593 := (HeckeWeil.Money.stepLL _ _ _ q574
                    (HeckeWeil.Money.stepLL _ _ _ q588 q592) :); have q594 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q554 q563) q593 :); have q600 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (@HeckeWeil.Money.payZero 77294382858107139808562799532999220979721023488 _) q599 (HeckeWeil.Money.flipEq _ _ q522) :); have q618 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q598 _ q605) q617
                    (@HeckeWeil.Money.weakenEq _ _ q520) :); have q631 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q609 _ q616) q630 (@HeckeWeil.Money.weakenEq _ _ q519) :);
                    have q642 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q639 (HeckeWeil.Money.payRight _ _ _ q641 _ q640) (@HeckeWeil.Money.flipEq q27 _ q513) :); have q657 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q652 q656
                    (@HeckeWeil.Money.flipEq q44 _ q512) :); have q658 := (HeckeWeil.Money.stepLL _ _ _ q631 (HeckeWeil.Money.stepLL _ _ _ q642 q657) :); have q659 := (HeckeWeil.Money.stepLL _ _ _
                    (HeckeWeil.Money.stepLL _ _ _ q600 q618) q658 :); have q674 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q665 _ q661) q673 (@HeckeWeil.Money.weakenEq q511 _ q510) :);
                    have q690 := (HeckeWeil.Money.stepLT _ _ _ q674 (HeckeWeil.Money.payLt _ _ _ _ _ _ q684 q689 q521) :); have q713 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q703 q709 q517)
                    (HeckeWeil.Money.payLe _ _ _ _ _ _ q711 q712 q516) :); have q714 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q693 q700 q518) q713 :); have q737 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q732
                    (HeckeWeil.Money.payLeft _ _ _ q736 _ q735) q508 :); have q738 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q727 q729 q509) q737 :); have q752 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q742
                    (HeckeWeil.Money.payPlus _ _ _ _ _ _ q749 q751) q507 :); have q770 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q768 (HeckeWeil.Money.payLeft _ _ _ q756 _ q769) q506 :); have q782 := (fun (q532 : q32 < q392) =>
                    have q725 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q708 _ q715) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q723 q724) (@HeckeWeil.Money.Bridge.cmpLt _ q32 q37
                    (HeckeWeil.Money.Bridge.right q32) _ q392 _ (@HeckeWeil.Money.Bridge.dyadic _ q29 q511 (@HeckeWeil.Money.Bridge.right q29) 1) q515 q532) :); have q776 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                    (HeckeWeil.Money.Bridge.right q26) _ _ _ (HeckeWeil.Money.Bridge.right q32) q514 (q505 q531 q530 q529 q528 q525 q514 q532) :); have q777 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q551 _ q773)
                    (HeckeWeil.Money.payRight _ _ _ q551 _ q775) q776 :); have q778 := (HeckeWeil.Money.stepTT _ _ _ q752 (HeckeWeil.Money.stepLT _ _ _ q770 q777) :); have q779 := (HeckeWeil.Money.stepTT _ _ _
                    (HeckeWeil.Money.stepTT _ _ _ q725 q738) q778 :); have q780 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q690 q714) q779 :); have q781 := (HeckeWeil.Money.stepLT _ _ _
                    (HeckeWeil.Money.stepLL _ _ _ q594 q659) q780 :); (HeckeWeil.Money.crash _ q781 :) :); (HeckeWeil.Money.refuteLt _ _ q782 :)
                  let q792 := q492 + q447
                  have q793 := HeckeWeil.Money.payScale 120 5 (q386 + q491 + q447) q792 q9 (@HeckeWeil.Money.payLeft 600 _ q492 q447 q9 (@HeckeWeil.Money.payLeft 600 q386 q440 q491 q9 (@HeckeWeil.Money.payLeaf 0 600 q9)))
                  have q794 := HeckeWeil.Money.payLeft _ _ _ q447 _ (@HeckeWeil.Money.payRight 120 q491 _ q386 q7 (@HeckeWeil.Money.payRight 120 q464 _ q490 q7 (@HeckeWeil.Money.payLeaf 120 120 q7)))
                  let q796 := HeckeWeil.Money.scale 240 q7
                  have q797 := HeckeWeil.Money.payLeft _ _ _ q796 _ (HeckeWeil.Money.payLeaf 60 2 q29)
                  have q798 := HeckeWeil.Money.payLeft _ _ _ q447 _ (HeckeWeil.Money.payRight _ _ _ q386 _ q797)
                  let q799 := HeckeWeil.Money.scale 60 q29
                  let q800 := q799 + q796
                  let q801 := q386 + q800 + q447
                  have q802 := HeckeWeil.Money.payScale 2 1 q801 (q386 + (q490 + q796) + q447) q29 q798
                  let q803 := q440 + q800 + q447
                  have q804 := HeckeWeil.Money.payScale 2 300 q801 q803 q9 (@HeckeWeil.Money.payLeft 600 _ _ q447 q9 (@HeckeWeil.Money.payLeft 600 q386 q440 q800 q9 (@HeckeWeil.Money.payLeaf 0 600 q9)))
                  have q806 := HeckeWeil.Money.payLeft _ _ _ q447 _ (@HeckeWeil.Money.payRight 120 _ q800 q440 q7 (@HeckeWeil.Money.payRight 120 q464 q796 q799 q7 (@HeckeWeil.Money.payLeaf 120 120 q7)))
                  let q807 := q440 + (q799 + q464)
                  let q808 := q807 + q447
                  have q809 := HeckeWeil.Money.payRight _ _ _ q807 _ (@HeckeWeil.Money.payLeft 60 q443 _ q446 q30 (@HeckeWeil.Money.payLeft 60 q441 _ q442 q30 (@HeckeWeil.Money.payLeaf 60 60 q30)))
                  have q810 := HeckeWeil.Money.payScale 60 1 q808 (q807 + (HeckeWeil.Money.scale 120 q30 + q442 + q446)) q30 q809
                  have q812 := HeckeWeil.Money.payLeft _ _ _ q447 _ (@HeckeWeil.Money.payRight 60 _ _ q440 q29 (@HeckeWeil.Money.payLeft 60 _ q799 q464 q29 (@HeckeWeil.Money.payLeaf 0 60 q29)))
                  let q813 := q440 + (HeckeWeil.Money.scale 0 q29 + q464)
                  have q814 := HeckeWeil.Money.payRight _ _ _ q813 _ (@HeckeWeil.Money.payLeft 60 q443 _ q446 q31 (@HeckeWeil.Money.payRight 60 q442 _ q441 q31 (@HeckeWeil.Money.payLeaf 60 60 q31)))
                  have q817 := HeckeWeil.Money.payRight _ _ _ q441 _ (HeckeWeil.Money.payLeaf 60 60 q31)
                  let q818 := HeckeWeil.Money.scale 0 q26
                  let q819 := q818 + q445
                  have q820 := HeckeWeil.Money.payRight _ _ _ q813 _ (HeckeWeil.Money.payLeft _ _ _ q819 _ q817)
                  have q821 := HeckeWeil.Money.payLeft _ _ _ q445 _ (HeckeWeil.Money.payLeaf 0 60 q26)
                  have q822 := HeckeWeil.Money.payRight 60 q819 q446 (q441 + HeckeWeil.Money.scale 120 q31) q26 q821
                  have q823 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q820 (HeckeWeil.Money.payRight _ _ _ q813 _ q822)
                  have q824 := HeckeWeil.Money.payRight _ _ _ q818 _ (HeckeWeil.Money.payLeaf 60 60 q32)
                  have q825 := HeckeWeil.Money.payRight _ _ _ q813 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q824)
                  have q827 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120 q32) _ (HeckeWeil.Money.payLeaf 0 31 q26)
                  have q828 := HeckeWeil.Money.payRight _ _ _ q813 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q827)
                  have q830 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 31 q26) _ (HeckeWeil.Money.payLeaf 91 29 q32)
                  have q831 := HeckeWeil.Money.payRight _ _ _ q813 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q830)
                  have q832 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 91 q32) _ (HeckeWeil.Money.payLeaf 31 29 q26)
                  have q833 := HeckeWeil.Money.payRight _ _ _ q813 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q832)
                  have q834 := HeckeWeil.Money.payRight _ _ _ q813 _ (@HeckeWeil.Money.payRight 31 q446 _ q443 q32 (@HeckeWeil.Money.payRight 31 q445 _ q444 q32 (@HeckeWeil.Money.payLeaf 60 31 q32)))
                  have q835 := HeckeWeil.Money.payLeft _ _ _ q447 _ (@HeckeWeil.Money.payRight 62 _ q491 q440 q29 (@HeckeWeil.Money.payLeft 62 _ q490 q464 q29 (@HeckeWeil.Money.payLeaf 0 62 q29)))
                  have q836 := HeckeWeil.Money.payScale 31 2 (q813 + q447) q792 q29 q835
                  have q841 := fun (q784 : q7 = q427) (q785 : q380 = q381) (q786 : q430 = q431) (q787 : q31 = q31) (q788 : q32 = q32) (q789 : 0 < q26) (q790 : q32 < q392) => have q795 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q793 q794
                    (HeckeWeil.Money.flipEq _ _ q784) :); have q805 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q802 q804 (HeckeWeil.Money.weakenEq _ _ q785) :); have q811 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (HeckeWeil.Money.payScale 60 2 q808 q803 q7 q806) q810 (HeckeWeil.Money.flipEq _ _ q786) :); have q815 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q812 q809) q814
                    (HeckeWeil.Money.flipEq _ _ q787) :); have q816 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q795 q805) (HeckeWeil.Money.stepLL _ _ _ q811 q815) :);
                    have q826 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q823 q825 (HeckeWeil.Money.flipEq _ _ q788) :); have q829 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 31 _) q828 q789 :); have q840 := (fun
                    (q791 : q32 ≤ q26) => have q837 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q831 q833 q791) (HeckeWeil.Money.payLt _ _ _ _ _ _ q834 q836 q790) :); have q838 := (HeckeWeil.Money.stepTT _ _ _
                    (HeckeWeil.Money.stepLT _ _ _ q826 q829) q837 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q816 q838) :) :); (HeckeWeil.Money.refuteLe _ _ q840 :)
                  have q842 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
                  have q843 := HeckeWeil.Money.LogConst.splitLog 299 24 1 11 rfl
                  have q844 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                  have q852 := HeckeWeil.Money.payRight _ _ _ q381 _ (HeckeWeil.Money.payLeaf 1 1 q29)
                  let q853 := q315 + q387
                  have q858 := fun (q846 : 0 < q43) (q847 : q310 ≤ q9) (q848 : q310 = q43) (q849 : q380 = q381) => have q851 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q393 _ q397)
                    (@HeckeWeil.Money.payLeft 300 q393 _ _ q9 (@HeckeWeil.Money.payLeft 300 q386 q381 q392 q9 (@HeckeWeil.Money.payLeaf 0 300 q9))) q847 :); have q857 := (fun (q850 : q29 < 0) =>
                    have q854 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q853 _ q852) (HeckeWeil.Money.payZero 1 (q390 + q853)) q850 :); have q855 := (HeckeWeil.Money.stepTT _ _ _ q854
                    (@HeckeWeil.Money.payLt 299 _ _ _ _ q43 (@HeckeWeil.Money.payZero 300 _) (@HeckeWeil.Money.payRight 300 q853 q388 q390 q43 q396) q846) :); have q856 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
                    (@HeckeWeil.Money.payLe 1 _ q389 _ q381 q380 q391 q394 (@HeckeWeil.Money.flipEq q380 q381 q849)) (@HeckeWeil.Money.payLe 300 _ _ _ q43 q310 (HeckeWeil.Money.payRight _ _ _ q393 _ q396)
                    (HeckeWeil.Money.payRight _ _ _ q393 _ q397) (@HeckeWeil.Money.flipEq q310 q43 q848))) (HeckeWeil.Money.stepLT _ _ _ q851 q855) :); (HeckeWeil.Money.crash _ q856 :) :); (HeckeWeil.Money.refuteLt _ _ q857 :)
                  have q859 := HeckeWeil.Money.protectCut _ q858 (HeckeWeil.Money.DB.mulPP _ _ q231 q239) q325 (HeckeWeil.Money.DB.rpLog _ _ _ q323 q324) (HeckeWeil.Money.DB.mulScale 299 0 q9)
                  have q863 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q864 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q863
                  have q865 := HeckeWeil.Money.payRight _ _ _ q410 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q864)
                  have q866 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q865)
                  let q867 := q410 + q84 + q24 + q50
                  have q868 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944 10000 q867 (q415 + q50) (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) q866
                  have q869 := HeckeWeil.Money.payLeaf 0 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1
                  have q870 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q869)
                  have q871 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q870)
                  have q872 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944 6932 q867 (q11 + q84 + q24 + q50) 1 q871
                  have q873 := HeckeWeil.Money.payLt _ _ _ _ _ _ q868 q872 HeckeWeil.Money.LogConst.upper
                  have q878 := fun (q1 : ¬q5 ≤ Param.X u ^ 33) => have q180 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q179 q1) :); have q181 := (HeckeWeil.Money.DB.mulLogP _ _
                    (HeckeWeil.Money.stepLT _ _ _ q156 q180) :); have q182 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q145 q154 (HeckeWeil.Money.weakenEq _ _ q181) :); have q206 := (HeckeWeil.Money.stepLL _ _ _ q182
                    (HeckeWeil.Money.payLe _ _ _ _ _ _ q186 q195 q205) :); have q207 := (HeckeWeil.Money.stepLL _ _ _ q129 (HeckeWeil.Money.stepLL _ _ _ q142 q206) :); have q279 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q274
                    (HeckeWeil.Money.payRight _ _ _ q277 _ q276) (HeckeWeil.Money.DB.logPosLt _ _ q278 q180) :); have q280 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q258 q265 q266)
                    (HeckeWeil.Money.stepLT _ _ _ q271 q279) :); have q425 := (HeckeWeil.Money.protectCut _ q424 (HeckeWeil.Money.stepLT _ _ _ q156 q180) :); have q845 := (HeckeWeil.Money.protectCut _ q783
                    (HeckeWeil.Money.protectCut _ q841) q406 q354 q327 q300 (HeckeWeil.Money.DB.mulLogP _ _ q405) q240 (HeckeWeil.Money.DB.mulLogP _ _ q204) q204 q425 (@HeckeWeil.Money.DB.logPosLe _ q42 (@Real.exp_pos _) q238) q266 q842
                    (HeckeWeil.Money.LogConst.splitLog 11 1 2 2 rfl) q843 HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) q844 (HeckeWeil.Money.NormLemma.rr q32) (HeckeWeil.Money.DB.powLog (q6 ^ 5) 2)
                    (HeckeWeil.Money.DB.powLog q6 22) (HeckeWeil.Money.NormLemma.rr q31) (HeckeWeil.Money.DB.mulScale 1 0 q7) (HeckeWeil.Money.DB.mulScale 299 0 q9) (HeckeWeil.Money.DB.powLog q6 5) :);
                    have q860 := (HeckeWeil.Money.protectCut _ q504 (HeckeWeil.Money.DB.powLog q6 5) (HeckeWeil.Money.DB.mulScale 299 0 q9) (HeckeWeil.Money.DB.mulScale 1 0 q7) (HeckeWeil.Money.NormLemma.rr q31)
                    (HeckeWeil.Money.NormLemma.rr q32) q845 q859 :); have q861 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q32) _ q437 _ (@HeckeWeil.Money.Bridge.dyadic _ q26 q27
                    (@HeckeWeil.Money.Bridge.right q26) 2) q425 q860 :); have q862 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 7098368 _ q359 _ q37 (@HeckeWeil.Money.payLeft 7098368 _ _ q49 q37
                    (@HeckeWeil.Money.payRight 7098368 q40 q184 q283 q37 q152))) q419 q861 :); have q874 := (HeckeWeil.Money.stepLT _ _ _ q407 (HeckeWeil.Money.stepLT _ _ _ q862 q873) :); have q875 := (HeckeWeil.Money.stepTT _ _ _
                    (HeckeWeil.Money.stepTT _ _ _ q301 q355) q874 :); have q876 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q255 q280) q875 :); have q877 := (HeckeWeil.Money.stepLT _ _ _
                    (HeckeWeil.Money.stepLL _ _ _ q102 q207) q876 :); (HeckeWeil.Money.crash _ q877 :)
                  exact byContradiction q878)
               | (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 648)
                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q5 : ℝ := Nat.cast (Param.D u)
                  let q6 := Real.log q5
                  let q7 := 650 * (3 * Param.L u + 2 * q6 + q5 ^ 2 * (1 / Param.X u ^ (50 * Param.B)))
                  let q8 : ℝ := Nat.cast (Param.r u)
                  let q9 := Real.log q8
                  have q10 := HeckeWeil.Money.payLeaf 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999229728776351315006281490425906745492276951121920000000000 263079103513915944872804176497648639640862719999999999999999999999999999999999999999999999999999997673780904580971318970101086238371386676392388198400000000 q9
                  let q11 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q6
                  have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1) _
                    (HeckeWeil.Money.payLeft _ _ _ q11 _ q10)
                  let q13 : ℝ := Nat.cast u.t
                  let q14 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q13
                  let q15 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q14
                  let q16 := HeckeWeil.Money.scale 98826506413013553251350570363371282812108800000000000000000000000000000000000000000000000000000000009882650641301355325135057036337128281210880000 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) + q15
                  let q17 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q16
                  let q18 := Real.log (q8 ^ 30200000000)
                  let q19 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q18
                  let q20 := Real.log q9
                  let q21 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 q20
                  let q22 := q19 + q21
                  let q23 := q8 ^ 10000000000
                  let q24 := Real.log q23
                  let q25 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q24
                  let q26 := q23⁻¹
                  let q27 := Real.log q26
                  let q28 := q5 ^ 2
                  let q29 := Real.log q28
                  let q30 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q29
                  let q31 := q25 + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q27 + q30)
                  let q32 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log 1) + q22 + q31
                  have q33 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q12)
                  let q34 := q26 * q28
                  let q35 := Real.log q34
                  let q36 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q35
                  let q37 := HeckeWeil.Money.NormLemma.qp 299 0 * q9
                  let q38 := HeckeWeil.Money.NormLemma.qp 1 0 * q6
                  let q39 := q37 + q38
                  let q40 := q39 + q34
                  let q41 := HeckeWeil.Money.NormLemma.qp 649 0 * q40
                  let q42 := Real.log q41
                  let q43 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q42
                  let q44 := q43 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 649 0))
                  let q45 := q36 + q44
                  let q46 := Real.log q40
                  let q47 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q46
                  let q48 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q13)
                  let q49 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q48
                  let q50 := q49 + HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q51 := q47 + q50
                  let q52 := q45 + q51
                  let q53 := Real.log q14
                  let q54 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 q53
                  let q55 := Real.log q13
                  let q56 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 q55
                  let q57 := Real.log (q8 ^ 20000000000)
                  let q58 := q56 + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q57
                  let q59 := q54 + q58 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))))
                  let q60 := q52 + q59
                  let q61 := HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1 + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999229728776351315006281490425906745492276951121920000000000 q9 + q11) + q17
                  let q62 := HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1 + (HeckeWeil.Money.scale 350191389445676191519428076000181301773598719999999999999999999999999999999999999999999999999999996903509680932286325251591512145116878953343510118400000000 q9 + q11)
                  let q63 := q62 + q17 + q32
                  have q64 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 30200000000 (q61 + q32 + q60)
                    (q63 + q60) q9 (HeckeWeil.Money.payLeft _ _ _ q60 _ q33)
                  have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log 1)) _
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q19 _ q21 q18
                    (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q18))
                  have q66 := HeckeWeil.Money.payRight _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q65)
                  have q67 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q8 30200000000)
                  have q68 := HeckeWeil.Money.payLe _ _ _ _ _ _ q64 (HeckeWeil.Money.payLeft _ _ _ q60 _ q66) q67
                  have q69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1) _
                    (@HeckeWeil.Money.payLeft 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999229728776351315006281490425906745492276951121920000000000 _ _ q11 q9
                    (@HeckeWeil.Money.payLeaf 0 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999229728776351315006281490425906745492276951121920000000000 q9))
                  let q70 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q18 + q21
                  let q71 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log 1) + q70
                  let q72 := q71 + q31
                  have q73 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q69)
                  let q74 := HeckeWeil.Money.scale 0 q9
                  let q75 := HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1 + (q74 + q11) + q17
                  have q76 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 10000000000 (q75 + q72 + q60)
                    (q61 + q72 + q60) q9 (HeckeWeil.Money.payLeft _ _ _ q60 _ q73)
                  have q77 := HeckeWeil.Money.payRight _ _ _ q75 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q31 _ q71 q24
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q25 _ _ q24
                    (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q24)))
                  have q78 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q8 10000000000)
                  have q79 := HeckeWeil.Money.payLe _ _ _ _ _ _ q76 (HeckeWeil.Money.payLeft _ _ _ q60 _ q77) q78
                  have q80 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q27
                  have q81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q24) _
                    (HeckeWeil.Money.payLeft _ _ _ q30 _ q80)
                  have q82 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q81)
                  have q83 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q24
                  let q84 := HeckeWeil.Money.scale 0 q27
                  have q85 := HeckeWeil.Money.payRight _ _ _ q71 _ (HeckeWeil.Money.payLeft _ _ _ (q84 + q30) _ q83)
                  have q86 := HeckeWeil.Money.payLeft _ _ _ q60 _ (HeckeWeil.Money.payRight _ _ _ q75 _ q85)
                  have q87 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q82) (HeckeWeil.Money.payNeg _ _ _ _ q86) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q23))
                  have q88 := HeckeWeil.Money.stepLL _ _ _ q68 (HeckeWeil.Money.stepLL _ _ _ q79 q87)
                  have q89 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q29
                  have q90 := HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (q84 + HeckeWeil.Money.scale 0 q29)
                    (q84 + q30) q25 q29 (HeckeWeil.Money.payRight _ _ _ q84 _ q89)
                  have q91 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q90)
                  have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1) _
                    (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q11 _ q74 q6
                    (@HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q6))
                  let q93 := q25 + (q84 + HeckeWeil.Money.scale 0 q29)
                  let q94 := q71 + q93
                  have q95 := HeckeWeil.Money.payLeft _ _ _ q94 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q92)
                  let q96 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910780448768 q6
                  let q97 := HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1 + (q74 + q96) + q17 + q94
                  have q98 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 2 (q75 + q94 + q60) (q97 + q60) q6
                    (HeckeWeil.Money.payLeft _ _ _ q60 _ q95)
                  have q99 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q5 2)
                  have q100 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q91) q98 q99
                  have q101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _
                    (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 _ q58 q54 q57
                    (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 _ _ q56 q57
                    (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q57)))
                  have q102 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q101)
                  have q103 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1) _
                    (@HeckeWeil.Money.payLeft 348449143727040986586495598010130648530943999999999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804487680000000000 q74 _ q96 q9
                    (@HeckeWeil.Money.payLeaf 0 348449143727040986586495598010130648530943999999999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804487680000000000 q9))
                  have q104 := HeckeWeil.Money.payLeft _ _ _ q94 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q103)
                  let q105 := HeckeWeil.Money.scale 0 q57
                  let q106 := q56 + q105
                  let q107 := q54 + q106
                  let q108 := q52 + (q107 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q109 := HeckeWeil.Money.scale 348449143727040986586495598010130648530943999999999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804487680000000000 q9 + q96
                  let q110 := HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1 + q109 + q17 + q94 + q108
                  have q111 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 20000000000 (q97 + q108) q110 q9
                    (HeckeWeil.Money.payLeft _ _ _ q108 _ q104)
                  have q112 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q8 20000000000)
                  have q113 := HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                  have q114 := HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q109 _ q113)
                  have q115 := HeckeWeil.Money.payLeft _ _ _ q108 _ (HeckeWeil.Money.payLeft _ _ _ q94 _ q114)
                  let q116 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 1 + q109
                  let q117 := q116 + q17
                  let q118 := q117 + q94
                  let q119 := q118 + q108
                  have q120 := HeckeWeil.Money.payScale 6850653424550099511383621537588897324535382016 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q119 q110 1 q115
                  have q121 := HeckeWeil.Money.payLeft _ _ _ q94 _ (@HeckeWeil.Money.payRight 6850653424550099511383621537588897324535382016 q17 _ q116 _ (@HeckeWeil.Money.payLeft 6850653424550099511383621537588897324535382016 _ _ q16 _
                    (@HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 6850653424550099511383621537588897324535382016 _)))
                  have q122 := HeckeWeil.Money.payScale 6850653424550099511383621537588897324535382016 1 q119 (q116 + (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q16) + q94 + q108)
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q108 _ q121)
                  have q123 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 q122 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                  have q124 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q102 q111 q112) q123
                  have q125 := HeckeWeil.Money.stepLL _ _ _ q88 (HeckeWeil.Money.stepLL _ _ _ q100 q124)
                  have q126 := HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 24 0))) _ q126
                  have q128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))) _ q127
                  have q129 := HeckeWeil.Money.payRight _ _ _ q52 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q128)
                  have q130 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q108 _ q121) (HeckeWeil.Money.payRight _ _ _ q118 _ q129) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                  have q131 := HeckeWeil.Money.payRight _ _ _ q117 _ (@HeckeWeil.Money.payLeft 6850653424550099511383621537588897324535382016 q71 _ q93 _ (@HeckeWeil.Money.payLeft 6850653424550099511383621537588897324535382016 _ _ q70 _
                    (@HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 6850653424550099511383621537588897324535382016 _)))
                  let q132 := q107 + (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q133 := HeckeWeil.Money.payLeft _ _ _ (q52 + q132) _ q131
                  have q134 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 6850653424550099511383621537588897324535382016 _) q133 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                  have q135 := HeckeWeil.Money.payLeft _ _ _ q51 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ q44 q36 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ _ q43 _
                    (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _)))
                  let q136 := HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log 1) + q70
                  let q137 := q136 + q93
                  let q138 := q117 + q137
                  have q139 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payLeft _ _ _ q132 _ q135)
                  have q140 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                  have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q140
                  have q142 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))) _ q141
                  let q143 := q36 + (q43 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))) + q51
                  have q144 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q142)
                  let q145 := q143 + (q107 + (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q146 := q138 + q145
                  have q147 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 1 (q138 + (q143 + q132)) q146
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q138 _ q144)
                  have q148 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0))
                  have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))) _ q148
                  have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q149
                  have q151 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q150)
                  have q152 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q147 (HeckeWeil.Money.payRight _ _ _ q138 _ q151)
                  have q153 := HeckeWeil.Money.payLe _ _ _ _ _ _ q139 q152 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 649 24 1 25 rfl))
                  have q154 := HeckeWeil.Money.stepLL _ _ _ q130 (HeckeWeil.Money.stepLL _ _ _ q134 q153)
                  have q155 := HeckeWeil.Money.payLeaf 98826506413013553251350570363371282812108800000000000000000000000000000000000000000000000000000000009882650641301355325135057036337128281210880000 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q155)
                  have q157 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q156)
                  let q158 := q116 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 107537735006189577916012960313624549025382399999999999999999999999999999999999999999999999999999999932855528276432855953284099627011677508905992192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q15)) + q137
                  have q159 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 1 q146 (q158 + q145) (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q145 _ q157)
                  have q160 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))
                  have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0))) _ q160
                  have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q161
                  have q163 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payRight _ _ _ q107 _ q162)
                  have q164 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 (HeckeWeil.Money.payRight _ _ _ q158 _ q163)
                  have q165 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q138 _ q151) q164 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 25 1 1 12 rfl))
                  have q166 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q42
                  have q167 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))) _ q166
                  have q168 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q167)
                  let q169 := q107 + (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q170 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payLeft _ _ _ q169 _ q168)
                  have q171 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 649 0))
                  let q172 := HeckeWeil.Money.scale 0 q42
                  have q173 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q171)
                  have q174 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q173)
                  let q175 := q172 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 649 0))
                  let q176 := q36 + q175
                  have q177 := HeckeWeil.Money.payRight _ _ _ q176 _
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q47 _ q50 q46
                    (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q46))
                  have q178 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payLeft _ _ _ q169 _ q177)
                  have q179 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q158 _ q174) q178
                  have q180 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.qp_nat 99)
                  have q181 := HeckeWeil.Money.NormLemma.ticomm q9 (HeckeWeil.Money.NormLemma.qp 99 0)
                  have q182 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q180 q181)
                  have q183 := HeckeWeil.Money.NormLemma.tr _ _ _ q182 (@HeckeWeil.Money.NormLemma.tr _ _ q37 (@HeckeWeil.Money.NormLemma.tiass' _ _ q9) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q9 q9
                    (@HeckeWeil.Money.NormLemma.qp_mul 2 0 99 0 299 0 rfl) (HeckeWeil.Money.NormLemma.rr q9)))
                  have q184 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q6)
                  have q185 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q183 q184
                  have q186 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 1)
                  have q187 := HeckeWeil.Money.NormLemma.tr _ _ _ q186 (HeckeWeil.Money.NormLemma.rpnat q5 1)
                  have q188 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q5 2) q187
                  have q189 := HeckeWeil.Money.Translate.rdiv 1 (Param.X u ^ (50 * Param.B))
                  have q190 := HeckeWeil.Money.Translate.rpowN (Param.X u) (50 * Param.B)
                  have q191 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 50 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 50 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                    (@HeckeWeil.Money.NormLemma.qp_nat 49) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 49 0 199999999 0 9999999999 0 rfl))
                  have q192 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q191
                  have q193 := HeckeWeil.Money.NormLemma.tr _ _ _ q192 (HeckeWeil.Money.NormLemma.rpnat q8 9999999999)
                  have q194 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q8 (Nat.cast (OfNat.ofNat (nat_lit 50) * Param.B))) _ q190 q193
                  have q195 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q194)
                  have q196 := HeckeWeil.Money.NormLemma.tr _ _ _ q195 (HeckeWeil.Money.NormLemma.ti1' q26)
                  have q197 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q188 (HeckeWeil.Money.NormLemma.tr _ _ _ q189 q196)
                  have q198 := HeckeWeil.Money.NormLemma.tr _ _ _ q197 (HeckeWeil.Money.NormLemma.ticomm q28 q26)
                  have q199 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q185 q198
                  have q200 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 649) q199
                  have q201 := HeckeWeil.Money.Translate.rpowN (Param.X u) (151 * Param.B)
                  have q202 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 151 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 151 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                    (@HeckeWeil.Money.NormLemma.qp_nat 150) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 150 0 199999999 0 30199999999 0 rfl))
                  have q203 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q202
                  have q204 := HeckeWeil.Money.NormLemma.tr _ _ _ q203 (HeckeWeil.Money.NormLemma.rpnat q8 30199999999)
                  have q205 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q8 (Nat.cast (OfNat.ofNat (nat_lit 151) * Param.B))) _ q201 q204
                  have q206 := HeckeWeil.Money.Translate.r_le q7 _ _ _ q200 q205
                  have q211 := HeckeWeil.Money.payLeaf 0 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q14
                  have q212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107537735006189577916012960313624549025382399999999999999999999999999999999999999999999999999999999932855528276432855953284099627011677508905992192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q211
                  have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q212
                  have q214 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q213)
                  let q215 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q46
                  have q216 := HeckeWeil.Money.payLeft _ _ _ (q176 + (q215 + q50) + q169) _ q214
                  have q217 := HeckeWeil.Money.payRight _ _ _ q176 _
                    (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q50 _ q215 q48
                    (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q49 _ _ q48
                    (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q48)))
                  let q218 := HeckeWeil.Money.scale 0 q14
                  let q219 := q116 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 107537735006189577916012960313624549025382399999999999999999999999999999999999999999999999999999999932855528276432855953284099627011677508905992192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q218))
                  let q220 := q219 + q137
                  have q221 := HeckeWeil.Money.payRight _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q169 _ q217)
                  have q222 := HeckeWeil.Money.NormLemma.ticomm q13 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q223 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                  have q224 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q222 q223)
                  let q225 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078044876759735478 q48
                  let q226 := q215 + (q225 + HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                  have q227 := HeckeWeil.Money.payLeft _ _ _ q226 _
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ q36 q175 q35
                    (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q35))
                  have q228 := HeckeWeil.Money.payRight _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q169 _ q227)
                  have q229 := HeckeWeil.Money.payRight _ _ _ q219 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q93 _ q136 q27
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ _ q25 q27
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q84 _ _ q27 q80)))
                  let q230 := HeckeWeil.Money.scale 0 q35
                  let q231 := q230 + q175
                  let q232 := q231 + q226
                  let q233 := q232 + q169
                  have q234 := HeckeWeil.Money.payRight _ _ _ q219 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ q31 q136 q29
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ _ q25 q29
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ q30 _ q29 q89)))
                  have q235 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q229) (HeckeWeil.Money.payLeft _ _ _ q233 _ q234)
                  have q236 := HeckeWeil.Money.DB.rpPos _ q13 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                  have q237 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q13)
                  have q238 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q237
                  have q239 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q238
                  have q240 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q239
                  have q241 := HeckeWeil.Money.Translate.yes _ _ q240 (Param.r_eq u)
                  have q242 := HeckeWeil.Money.stepTL _ _ _ q236 (HeckeWeil.Money.flipEq _ _ q241)
                  have q243 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q23) (HeckeWeil.Money.DB.evenPos _ 10000000000 q242)
                  have q244 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.B)
                  have q245 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 100 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                    (HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl))
                  have q246 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q245
                  have q247 := HeckeWeil.Money.NormLemma.tr _ _ _ q246 (HeckeWeil.Money.NormLemma.rpnat q8 19999999999)
                  have q248 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q8 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.B))) _ q244 q247
                  have q249 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q248
                  have q250 := HeckeWeil.Money.Translate.yes _ _ q249 (Param.D_real u)
                  have q251 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 20000000000 q242) (HeckeWeil.Money.flipEq _ _ q250)
                  have q252 := HeckeWeil.Money.DB.mulPP _ _ q243 (HeckeWeil.Money.DB.evenPos _ 2 q251)
                  have q253 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q252)
                  have q254 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q216 q221 q224) (HeckeWeil.Money.payLe _ _ _ _ _ _ q228 q235 q253)
                  have q256 := HeckeWeil.Money.payLeaf 0 6850653424550099511383621537588897324535382016 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q257 := HeckeWeil.Money.payRight _ _ _ q215 _ (HeckeWeil.Money.payRight _ _ _ q225 _ q256)
                  let q258 := HeckeWeil.Money.scale 0 q55
                  let q259 := q258 + q105
                  have q260 := HeckeWeil.Money.payLeft _ _ _ (q54 + q259 + (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))))) _ (HeckeWeil.Money.payRight _ _ _ q231 _ q257)
                  let q261 := q136 + q31
                  let q262 := q219 + q261
                  have q263 := HeckeWeil.Money.payLeaf 0 6850653424550099511383621537588897324535382016 q55
                  have q264 := HeckeWeil.Money.payRight _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q105 _ q263)
                  have q265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ q264
                  have q266 := HeckeWeil.Money.payRight _ _ _ q262 _ (HeckeWeil.Money.payRight _ _ _ q232 _ q265)
                  have q267 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q262 _ q260) q266
                  have q268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (@HeckeWeil.Money.payLeft 6850653424550099511383621537588897324535382016 q54 _ q259 q53
                    (@HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 6850653424550099511383621537588897324535382016 q53))
                  let q269 := q231 + (q215 + (q225 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
                  have q270 := HeckeWeil.Money.payRight _ _ _ q262 _ (HeckeWeil.Money.payRight _ _ _ q269 _ q268)
                  have q279 := fun (q271 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q272 : HeckeWeil.Money.scale 10000 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q274 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q271 :);
                    have q275 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                    (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q272 :); have q278 := (fun (q273 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                    have q276 := (HeckeWeil.Money.stepTL _ _ _ q275 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q273) :);
                    (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q274 q276) :) :); (HeckeWeil.Money.refuteLe _ _ q278 :)
                  have q280 := HeckeWeil.Money.protectCut _ q279 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                  have q281 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                  have q282 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                    (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                    (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                  have q283 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q282
                  have q284 := HeckeWeil.Money.NormLemma.tr _ _ _ q283 (@HeckeWeil.Money.NormLemma.ti1' _)
                  have q285 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q284
                  have q286 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q285) (HeckeWeil.Money.NormLemma.rr q13)
                  have q287 := HeckeWeil.Money.Translate.yes _ _ q286 (Param.t_big u)
                  have q288 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q287
                  have q289 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q280 q288)
                  have q290 := HeckeWeil.Money.payLe _ _ _ _ _ _ q267 q270 (HeckeWeil.Money.flipEq _ _ q289)
                  have q291 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 98826506413013553251350570363371282812108800000000000000000000000000000000000000000000000000000000009882650641301355325135057036337128281210880000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q218 _ q291)
                  have q293 := HeckeWeil.Money.payLeft _ _ _ q261 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q292)
                  let q294 := HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 q53
                  let q295 := q294 + q259
                  let q296 := q269 + (q295 + (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q297 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q218)
                  let q298 := q116 + q297 + q261 + q296
                  have q299 := HeckeWeil.Money.payScale 9882650641301355325135057036337128281210880000000000000000000000000000000000000000000000000000000000988265064130135532513505703633712828121088 10000 q298 (q262 + q296) (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q296 _ q293)
                  have q300 := HeckeWeil.Money.payLeft _ _ _ q261 _
                    (@HeckeWeil.Money.payLeft 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 q116 _ q297 _
                    (@HeckeWeil.Money.payLeft 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 _ _ q109 _
                    (@HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 _)))
                  let q301 := HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000013701306849100199022767243075177794649070764032 1 + q109
                  let q302 := q301 + q297 + q261
                  let q303 := q302 + q296
                  have q304 := HeckeWeil.Money.payScale 9882650641301355325135057036337128281210880000000000000000000000000000000000000000000000000000000000988265064130135532513505703633712828121088 6932 q298 q303 1
                    (HeckeWeil.Money.payLeft _ _ _ q296 _ q300)
                  have q305 := HeckeWeil.Money.payLt _ _ _ _ _ _ q299 q304 HeckeWeil.Money.LogConst.upper
                  let q306 := q269 + (q295 + (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q307 := q302 + q306
                  have q308 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 4096 q307 q303 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ q296 q302 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ _ q269 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ _ q295 _ q162)))
                  have q309 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 32237500736172407682361451871567140932812799999999999999999999999999999999999999999999999999999999714946991990557442998408981345079301072608034816
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q218 _ q309)
                  have q311 := HeckeWeil.Money.payLeft _ _ _ q261 _ (HeckeWeil.Money.payRight _ _ _ q301 _ q310)
                  let q312 := q301 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 40948729329348432347023841821820407146086399999999999999999999999999999999999999999999999999999999637919869625688943626558023935753850300303147008
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q218)) + q261
                  let q313 := q312 + q306
                  have q314 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 15158 q307 q313 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q306 _ q311)
                  have q315 := HeckeWeil.Money.LogConst.powBound 12 1 4096 15158 rfl
                  have q316 := HeckeWeil.Money.stepTL _ _ _ q305 (HeckeWeil.Money.payLe _ _ _ _ _ _ q308 q314 q315)
                  let q317 := q269 + (q295 + (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q318 := q312 + q317
                  have q319 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 4096 q318 q313 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 24 0))
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ q306 q312 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ _ q269 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ _ q295 _ q142)))
                  have q320 := HeckeWeil.Money.payLeaf 40948729329348432347023841821820407146086399999999999999999999999999999999999999999999999999999999637919869625688943626558023935753850300303147008 40455319897313071575001948641044343239475199999999999999999999999999999999999999999999999999999999642282733978386573473791769570266424660453228544
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q218 _ q320)
                  have q322 := HeckeWeil.Money.payLeft _ _ _ q261 _ (HeckeWeil.Money.payRight _ _ _ q301 _ q321)
                  let q323 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 81404049226661503922025790462864750385561599999999999999999999999999999999999999999999999999999999280202603604075517100349793506020274960756375552
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q218)
                  let q324 := q301 + q323 + q261
                  have q325 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981194550203889526520544199851238903620042752 19022 q318 (q324 + q317) (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q317 _ q322)
                  have q326 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                  have q327 := HeckeWeil.Money.payRight _ _ _ q294 _ (HeckeWeil.Money.payLeft _ _ _ q105 _ q263)
                  have q328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ q327
                  have q329 := HeckeWeil.Money.payRight _ _ _ q324 _ (HeckeWeil.Money.payRight _ _ _ q269 _ q328)
                  have q330 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 6850653424550099511383621537588897324535382016 _ q317 q324 _ (@HeckeWeil.Money.payRight 6850653424550099511383621537588897324535382016 _ _ q269 _
                    (@HeckeWeil.Money.payRight 6850653424550099511383621537588897324535382016 _ _ q295 _ q128))) q329 (@HeckeWeil.Money.DB.logPosLe _ q13 (@Real.exp_pos _) q287)
                  have q331 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q48
                  have q332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q331
                  have q333 := HeckeWeil.Money.payRight _ _ _ q231 _ (HeckeWeil.Money.payRight _ _ _ q215 _ q332)
                  let q334 := q294 + q106 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q335 := HeckeWeil.Money.payRight _ _ _ q324 _ (HeckeWeil.Money.payLeft _ _ _ q334 _ q333)
                  have q336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000013701306849100199022767243075177794649070764032 1) _
                    (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 _ _ q96 q9
                    (@HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943999999999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804487680000000000 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q9))
                  have q337 := HeckeWeil.Money.payLeft _ _ _ q261 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q336)
                  let q338 := q49 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q339 := q215 + q338
                  let q340 := q231 + q339 + q334
                  have q341 := HeckeWeil.Money.DB.logPosLe _ _ q236 (HeckeWeil.Money.flipEq _ _ q241)
                  have q342 := HeckeWeil.Money.payLe _ _ _ _ _ _ q335 (HeckeWeil.Money.payLeft _ _ _ q340 _ q337) q341
                  have q343 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q319 q325 q326) (HeckeWeil.Money.stepLL _ _ _ q330 q342)
                  have q344 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q290 q316) q343
                  have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log 1)) _
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q19 _ q21 q18
                    (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q18))
                  let q346 := HeckeWeil.Money.scale 350191389445676191519428076000181301773598719999999999999999999999999999999999999999999999999999996903509680932286325251591512145116878953343510118379867739 q9
                  let q347 := HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000013701306849100199022767243075177794649070764032 1 + (q346 + q96) + q323
                  have q348 := HeckeWeil.Money.payRight _ _ _ q347 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q345)
                  have q349 := HeckeWeil.Money.payLeft _ _ _ q334 _
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q231 _ q339 q42
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q175 q44 q230 q42
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q172 q43 _ q42 q166)))
                  let q350 := HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log 1) + q22 + q31
                  have q351 := HeckeWeil.Money.payRight _ _ _ (q347 + q350) _ q349
                  have q354 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q6
                  have q355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000013701306849100199022767243075177794649070764032 1) _
                    (HeckeWeil.Money.payRight _ _ _ q346 _ q354)
                  have q356 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q355)
                  let q357 := q230 + q44
                  let q358 := q357 + q339
                  have q359 := HeckeWeil.Money.payLeft _ _ _ (q358 + q334) _ q356
                  have q360 := HeckeWeil.Money.payRight _ _ _ q294 _
                    (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q105 _ q56 q57
                    (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384 q57))
                  have q361 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ q360
                  let q362 := q346 + q11
                  let q363 := HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000013701306849100199022767243075177794649070764032 1 + q362
                  have q364 := HeckeWeil.Money.payRight _ _ _ (q363 + q323 + q350) _ (HeckeWeil.Money.payRight _ _ _ q358 _ q361)
                  have q365 := HeckeWeil.Money.DB.logPosLe _ _ q251 (HeckeWeil.Money.weakenEq _ _ q250)
                  have q366 := HeckeWeil.Money.payLeft _ _ _ q350 _
                    (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q323 _ q363 q14
                    (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 _ _ _ q14
                    (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 q218 q15 _ q14 q211)))
                  have q367 := HeckeWeil.Money.payLeft _ _ _ (q358 + (q294 + q58 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))) _ q366
                  have q368 := HeckeWeil.Money.payLt _ _ _ _ _ _
                    (@HeckeWeil.Money.payZero 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438379867739 _) q367
                    (HeckeWeil.Money.DB.mulPP _ _ q280 q288)
                  have q369 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q359 q364 q365) q368
                  have q370 := HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 6850653424550099511383621537588897324535382016 q53
                  have q371 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q370)
                  let q372 := q363 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 81404049226661503922025790462864750385561599999999999999999999999999999999999999999999999999999999280202603604075517100349793506020274960756375552
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q15))
                  have q373 := HeckeWeil.Money.payRight _ _ _ (q372 + q350) _ (HeckeWeil.Money.payRight _ _ _ q358 _ q371)
                  have q374 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log 1)) _ (@HeckeWeil.Money.payRight 6850653424550099511383621537588897324535382016 q21 _ q19 q20
                    (@HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 6850653424550099511383621537588897324535382016 q20))
                  have q375 := HeckeWeil.Money.payRight _ _ _ q372 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q374)
                  let q376 := q358 + q59
                  have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q48) _ (HeckeWeil.Money.payLeaf 0 1 q14)
                  have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q380
                  have q382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ (@HeckeWeil.Money.payRight 1 _ _ q218 q48 (@HeckeWeil.Money.payLeaf 1 1 q48))
                  have q387 := fun (q377 : q48 = q14) (q378 : q48 ≤ q9) => have q383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q382 (HeckeWeil.Money.flipEq _ _ q377) :); have q386 := (fun (q379 : q9 < q14) =>
                    have q384 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q48 q9 q382 (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q378) (@HeckeWeil.Money.payLt 0 _ _ _ q9 q14
                    (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q381 q379) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q383 q384) :) :); (HeckeWeil.Money.refuteLt _ _ q386 :)
                  have q388 := HeckeWeil.Money.protectCut _ q387 (HeckeWeil.Money.DB.rpLog _ _ _ q222 q223) q341
                  have q389 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q14) _ _ _ (HeckeWeil.Money.Bridge.right q9) (HeckeWeil.Money.DB.mulPP _ _ q280 q288) q388
                  have q390 := HeckeWeil.Money.payLe _ _ _ _ _ _ q373 (HeckeWeil.Money.payLeft _ _ _ q376 _ q375) q389
                  have q391 := HeckeWeil.Money.payLeaf 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 6850653424550099511383621537588897324535382016 1
                  let q392 := HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 81404049226661503922025790462864750385561600000000000000000000000000000000000000000000000000000000157086241946488254557453350317399132501285273600
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q15)
                  have q393 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payLeft _ _ _ q362 _ q391)
                  let q394 := HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 (Real.log 1) + (q19 + HeckeWeil.Money.scale 13701306849100199022767243075177794649070764032 q20) + q31
                  have q395 := HeckeWeil.Money.payLeft _ _ _ q376 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q393)
                  have q396 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 6850653424550099511383621537588897324535382016 _ _ q376 q20 (@HeckeWeil.Money.payRight 6850653424550099511383621537588897324535382016 q350 _ _ q20
                    (HeckeWeil.Money.payLeft _ _ _ q31 _ q374))) q395
                  have q397 := HeckeWeil.Money.payLeaf 81404049226661503922025790462864750385561599999999999999999999999999999999999999999999999999999999280202603604075517100349793506020274960756375552 876883638342412737457103556811378857540528898048
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q397)
                  have q399 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payRight _ _ _ q363 _ q398)
                  let q400 := q372 + q394 + q376
                  have q401 := HeckeWeil.Money.payScale 6850653424550099511383621537588897324535382016 128 q400 (q363 + q392 + q394 + q376) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q376 _ q399)
                  have q402 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q396 (HeckeWeil.Money.payNeg _ _ _ _ q401)
                  let q403 := q20 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q404 := HeckeWeil.Money.payScale 20132261 340282366920938463463374607431768211456
                    (HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1 + q362 + q392 + q350 + q376) q400 q403 q402
                  have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68506534245500995113836215375888973245353820160000000000000000000000000000000000000000000000000000006850653424550099511383621537588897324535382016 1) _
                    (@HeckeWeil.Money.payLeft 20132261 q346 _ q11 q9
                    (@HeckeWeil.Money.payLeaf 350191389445676191519428076000181301773598719999999999999999999999999999999999999999999999999999996903509680932286325251591512145116878953343510118379867739 20132261 q9))
                  have q406 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payLeft _ _ _ q392 _ q405)
                  have q411 := fun (q407 : 0 < q37) => have q410 := (fun (q408 : q9 ≤ 0) => have q409 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 299 0 q9) q408 :); (HeckeWeil.Money.absurdLe _ _ q409 q407 :) :);
                    (HeckeWeil.Money.refuteLe _ _ q410 :)
                  let q413 := HeckeWeil.Money.scale 1 q37
                  let q414 := HeckeWeil.Money.scale 300 q9
                  let q419 := HeckeWeil.Money.scale 300 q48
                  let q420 := HeckeWeil.Money.scale 300 q14 + q419
                  let q421 := q74 + q413 + q420
                  let q422 := q414 + q413
                  have q423 := HeckeWeil.Money.payScale 1 300 q421 (q422 + q420) q9 (@HeckeWeil.Money.payLeft 300 _ _ _ q9 (@HeckeWeil.Money.payLeft 300 q74 q414 q413 q9 (@HeckeWeil.Money.payLeaf 0 300 q9)))
                  let q424 := q74 + HeckeWeil.Money.scale 2 q37
                  have q425 := HeckeWeil.Money.payScale 1 1 q421 (q424 + q420) q37 (@HeckeWeil.Money.payLeft 1 _ _ q420 q37 (@HeckeWeil.Money.payRight 1 q413 _ q74 q37 (@HeckeWeil.Money.payLeaf 1 1 q37)))
                  have q427 := HeckeWeil.Money.payLeft _ _ _ q419 _ (HeckeWeil.Money.payLeaf 0 300 q14)
                  have q428 := HeckeWeil.Money.payRight _ _ _ q424 _ (@HeckeWeil.Money.payRight 300 q419 _ q218 q48 (@HeckeWeil.Money.payLeaf 300 300 q48))
                  have q435 := fun (q412 : q413 = q414) (q415 : q48 = q14) (q416 : q48 ≤ q9) (q417 : 0 < q14) => have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q423 q425 (HeckeWeil.Money.flipEq _ _ q412) :);
                    have q429 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q424 _ q427) q428 (HeckeWeil.Money.flipEq _ _ q415) :); have q430 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q428
                    (@HeckeWeil.Money.payLeft 300 q424 _ _ q9 (@HeckeWeil.Money.payLeft 300 q74 q414 _ q9 (@HeckeWeil.Money.payLeaf 0 300 q9))) q416 :); have q434 := (fun (q418 : q37 ≤ 0) => have q431 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (@HeckeWeil.Money.payLeft 1 q422 _ q420 q37 (@HeckeWeil.Money.payRight 1 q413 _ q414 q37 (@HeckeWeil.Money.payLeaf 1 1 q37))) (@HeckeWeil.Money.payZero 1 _) q418 :); have q432 := (HeckeWeil.Money.stepTL _ _ _
                    (@HeckeWeil.Money.payLt 299 _ _ _ _ q14 (@HeckeWeil.Money.payZero 300 _) (@HeckeWeil.Money.payRight 300 _ q420 _ q14 q427) q417) q431 :); have q433 := (HeckeWeil.Money.stepLT _ _ _
                    (HeckeWeil.Money.stepLL _ _ _ q426 q429) (HeckeWeil.Money.stepLT _ _ _ q430 q432) :); (HeckeWeil.Money.crash _ q433 :) :); (HeckeWeil.Money.refuteLe _ _ q434 :)
                  have q436 := HeckeWeil.Money.protectCut _ q435 (HeckeWeil.Money.DB.mulScale 299 0 q9) (HeckeWeil.Money.DB.rpLog _ _ _ q222 q223) q341 (HeckeWeil.Money.DB.mulPP _ _ q280 q288)
                  have q437 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q9) 128 (HeckeWeil.Money.protectCut _ q411 q436)
                  have q438 := HeckeWeil.Money.payLe _ _ _ _ _ _ q404 (HeckeWeil.Money.payLeft _ _ _ q376 _ q406) q437
                  have q439 := HeckeWeil.Money.payLeft _ _ _ q59 _
                    (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 _ q339 q357 q46
                    (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q47 q215 q338 q46
                    (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q46)))
                  let q440 := q62 + q392 + q350
                  have q441 := HeckeWeil.Money.payLeaf 81404049226661503922025790462864750385561600000000000000000000000000000000000000000000000000000000157086241946488254557453350317399132501285273600 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455390224384
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q442 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q441)
                  have q443 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q442)
                  let q444 := q47 + q338
                  let q445 := q357 + q444 + q59
                  let q446 := q62 + (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 98826506413013553251350570363371282812108800000000000000000000000000000000000000000000000000000000003031997216751255813751435498748230956675497984
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q15))
                  let q447 := q446 + q350
                  have q448 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 2 (q440 + q445) (q447 + q445)
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q445 _ q443)
                  have q449 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227695112192 q35
                  have q450 := HeckeWeil.Money.payLeft _ _ _ q444 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q449)
                  have q451 := HeckeWeil.Money.payRight _ _ _ q447 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q450)
                  have q456 := fun (q452 : 0 < q41) => have q455 := (fun (q453 : q40 ≤ 0) => have q454 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 649 0 q40) q453 :); (HeckeWeil.Money.absurdLe _ _ q454 q452 :) :);
                    (HeckeWeil.Money.refuteLe _ _ q455 :)
                  let q459 := HeckeWeil.Money.scale 1 q38
                  let q460 := HeckeWeil.Money.scale 2 q6
                  let q464 := HeckeWeil.Money.scale 20000000000 q9
                  let q467 := HeckeWeil.Money.scale 2 q38
                  let q470 := HeckeWeil.Money.scale 4 q34
                  let q471 := HeckeWeil.Money.scale 240000000000 q9
                  have q472 := HeckeWeil.Money.payRight _ _ _ q471 _ (HeckeWeil.Money.payLeaf 0 800000000 q37)
                  let q473 := HeckeWeil.Money.scale 18 q38
                  let q474 := HeckeWeil.Money.scale 12 q6 + q473
                  let q475 := HeckeWeil.Money.scale 12 q39
                  let q476 := HeckeWeil.Money.scale 12 q34
                  let q477 := q475 + q476
                  let q478 := HeckeWeil.Money.scale 12 q57
                  let q479 := HeckeWeil.Money.scale 12 q40 + q478
                  let q480 := q477 + q479
                  have q481 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q472)
                  let q482 := HeckeWeil.Money.scale 0 q37
                  let q483 := q471 + q482 + q474 + q480
                  have q484 := HeckeWeil.Money.payScale 800000000 1 q483 (q471 + HeckeWeil.Money.scale 800000000 q37 + q474 + q480) q37 q481
                  have q485 := HeckeWeil.Money.payLeft _ _ _ q480 _ (@HeckeWeil.Money.payLeft 240000000000 _ _ q474 q9 (@HeckeWeil.Money.payLeft 240000000000 q471 _ q482 q9 (@HeckeWeil.Money.payLeaf 240000000000 240000000000 q9)))
                  let q486 := HeckeWeil.Money.scale 480000000000 q9
                  let q487 := q486 + q482
                  let q488 := q487 + q474 + q480
                  have q489 := HeckeWeil.Money.payScale 800000000 300 q483 q488 q9 q485
                  have q491 := HeckeWeil.Money.payLeft _ _ _ q480 _ (@HeckeWeil.Money.payRight 12 _ q474 q487 q6 (@HeckeWeil.Money.payLeft 12 _ _ q473 q6 (@HeckeWeil.Money.payLeaf 0 12 q6)))
                  let q492 := HeckeWeil.Money.scale 0 q6
                  let q493 := q487 + (q492 + q473) + q480
                  have q494 := HeckeWeil.Money.payLeft _ _ _ q480 _ (@HeckeWeil.Money.payRight 6 _ _ q487 q38 (@HeckeWeil.Money.payRight 6 q473 _ q492 q38 (@HeckeWeil.Money.payLeaf 18 6 q38)))
                  let q495 := q492 + HeckeWeil.Money.scale 24 q38
                  let q496 := q487 + q495
                  have q497 := HeckeWeil.Money.payScale 6 1 q493 (q496 + q480) q38 q494
                  have q499 := HeckeWeil.Money.payRight _ _ _ q496 _ (@HeckeWeil.Money.payLeft 12 _ q477 q479 q39 (@HeckeWeil.Money.payLeft 12 _ q475 q476 q39 (@HeckeWeil.Money.payLeaf 0 12 q39)))
                  have q500 := HeckeWeil.Money.payRight _ _ _ q486 _ (HeckeWeil.Money.payLeaf 0 12 q37)
                  let q501 := HeckeWeil.Money.scale 0 q39 + q476
                  let q502 := q501 + q479
                  have q503 := HeckeWeil.Money.payLeft _ _ _ q502 _ (HeckeWeil.Money.payLeft _ _ _ q495 _ q500)
                  let q504 := HeckeWeil.Money.scale 12 q37
                  let q505 := q486 + q504
                  have q506 := HeckeWeil.Money.payRight _ _ _ q505 _ (@HeckeWeil.Money.payRight 12 _ _ q492 q38 (@HeckeWeil.Money.payLeaf 24 12 q38))
                  have q507 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q503 (HeckeWeil.Money.payLeft _ _ _ q502 _ q506)
                  have q509 := HeckeWeil.Money.payRight _ _ _ q501 _ (@HeckeWeil.Money.payLeft 12 _ _ q478 q40 (@HeckeWeil.Money.payLeaf 0 12 q40))
                  let q510 := HeckeWeil.Money.scale 36 q38
                  let q511 := q492 + q510
                  let q512 := q505 + q511
                  let q513 := HeckeWeil.Money.scale 0 q40
                  let q514 := q513 + q478
                  have q515 := HeckeWeil.Money.payLeft _ _ _ q514 _ (@HeckeWeil.Money.payLeft 12 _ q475 q476 q39 (@HeckeWeil.Money.payLeaf 0 12 q39))
                  have q516 := HeckeWeil.Money.payLeft _ _ _ q514 _ (@HeckeWeil.Money.payRight 12 q476 _ q475 q34 (@HeckeWeil.Money.payLeaf 12 12 q34))
                  have q517 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q512 _ q515) (HeckeWeil.Money.payRight _ _ _ q512 _ q516)
                  let q520 := q475 + HeckeWeil.Money.scale 24 q34
                  let q521 := q520 + q514
                  have q522 := HeckeWeil.Money.payLeft _ _ _ q521 _ (@HeckeWeil.Money.payLeft 240000000000 _ q505 q511 q9 (@HeckeWeil.Money.payLeft 240000000000 q471 q486 q504 q9 (@HeckeWeil.Money.payLeaf 240000000000 240000000000 q9)))
                  let q523 := q471 + q504
                  let q524 := q523 + q511
                  have q525 := HeckeWeil.Money.payScale 12 20000000000 (q524 + q521) (q512 + q521) q9 q522
                  have q526 := HeckeWeil.Money.payRight _ _ _ q513 _ (HeckeWeil.Money.payLeaf 12 12 q57)
                  have q527 := HeckeWeil.Money.payRight _ _ _ q524 _ (HeckeWeil.Money.payRight _ _ _ q520 _ q526)
                  have q529 := HeckeWeil.Money.payLeft _ _ _ q521 _ (@HeckeWeil.Money.payRight 12 q511 _ q523 q6 (@HeckeWeil.Money.payLeft 12 q492 _ q510 q6 (@HeckeWeil.Money.payLeaf 0 12 q6)))
                  have q531 := HeckeWeil.Money.payLeft _ _ _ q521 _ (@HeckeWeil.Money.payRight 18 q474 _ q523 q38 (@HeckeWeil.Money.payRight 18 q473 q510 _ q38 (@HeckeWeil.Money.payLeaf 18 18 q38)))
                  let q532 := q523 + q474
                  have q533 := HeckeWeil.Money.payScale 9 2 (q532 + q521) (q523 + (HeckeWeil.Money.scale 12 q6 + q510) + q521) q38 q531
                  have q534 := HeckeWeil.Money.payRight _ _ _ q532 _ (@HeckeWeil.Money.payRight 9 q514 _ q520 q40 (@HeckeWeil.Money.payLeft 9 q513 _ q478 q40 (@HeckeWeil.Money.payLeaf 0 9 q40)))
                  let q535 := HeckeWeil.Money.scale 9 q40 + q478
                  have q536 := HeckeWeil.Money.payLeft _ _ _ q535 _ (@HeckeWeil.Money.payRight 12 q476 _ q475 q34 (@HeckeWeil.Money.payLeaf 12 12 q34))
                  have q537 := HeckeWeil.Money.payScale 3 4 (q532 + (q477 + q535)) (q532 + (q520 + q535)) q34 (HeckeWeil.Money.payRight _ _ _ q532 _ q536)
                  have q538 := HeckeWeil.Money.payRight _ _ _ q477 _ (@HeckeWeil.Money.payLeft 3 _ _ q478 q40 (@HeckeWeil.Money.payLeaf 9 3 q40))
                  have q540 := HeckeWeil.Money.payLeft _ _ _ q480 _ (@HeckeWeil.Money.payLeft 799999988 q523 _ q474 q37 (@HeckeWeil.Money.payRight 799999988 q504 _ q471 q37 (@HeckeWeil.Money.payLeaf 12 799999988 q37)))
                  have q545 := fun (q457 : q413 = q414) (q458 : q459 = q460) (q461 : q39 = q39) (q462 : q40 = q40) (q463 : q57 = q464) (q465 : q57 ≤ q6) (q466 : q467 ≤ q40) (q468 : 0 ≤ q37) =>
                    have q490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q484 q489 (HeckeWeil.Money.weakenEq _ _ q457) :); have q498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payScale 6 2 q493 q488 q6 q491) q497
                    (HeckeWeil.Money.flipEq _ _ q458) :); have q508 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q499 q507 (HeckeWeil.Money.weakenEq _ _ q461) :); have q518 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (HeckeWeil.Money.payRight _ _ _ q512 _ q509) q517 (HeckeWeil.Money.weakenEq _ _ q462) :); have q519 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q490 q498) (HeckeWeil.Money.stepLL _ _ _ q508 q518) :);
                    have q528 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q525 q527 (HeckeWeil.Money.flipEq _ _ q463) :); have q530 := (HeckeWeil.Money.stepLL _ _ _ q528 (HeckeWeil.Money.payLe _ _ _ _ _ _ q527 q529 q465) :);
                    have q541 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 799999988 _) q540 q468 :); have q544 := (fun (q469 : q470 < q40) => have q539 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q537
                    (HeckeWeil.Money.payRight _ _ _ q532 _ q538) q469 :); have q542 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q533 q534 q466) (HeckeWeil.Money.stepTL _ _ _ q539 q541) :);
                    have q543 := (HeckeWeil.Money.stepLT _ _ _ q519 (HeckeWeil.Money.stepLT _ _ _ q530 q542) :); (HeckeWeil.Money.crash _ q543 :) :); (HeckeWeil.Money.refuteLt _ _ q544 :)
                  have q546 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 20000000000 q242) (HeckeWeil.Money.flipEq _ _ q250)
                  let q552 := Real.log q6
                  let q554 := Real.log q38
                  have q578 := HeckeWeil.Money.payRight _ _ _
                    (HeckeWeil.Money.scale 729465738223386131943311420592680147996184150015929016320000000000000000000000000000000000000000000072946573822338613194331142059268014799618415001600000000 1) _
                    (HeckeWeil.Money.payLeaf 0 214370713600000000 q9)
                  have q579 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971456299096
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q578
                  let q580 := HeckeWeil.Money.scale 7098368 q18
                  let q581 := HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632 (Real.log 1) + q580
                  let q582 := HeckeWeil.Money.scale 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990768070192146223889074735487012753561505187967794878126444 q20
                  let q583 := HeckeWeil.Money.scale 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 q552
                  let q584 := HeckeWeil.Money.scale 7098368 q554
                  let q585 := q583 + q584
                  let q586 := q582 + q585
                  let q587 := q581 + q586
                  let q588 := HeckeWeil.Money.scale 7098368 q42
                  let q589 := q588 + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))
                  let q590 := HeckeWeil.Money.scale 7098368 q46
                  let q591 := HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632 q53
                  let q592 := HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q591
                  let q593 := q590 + q592
                  let q594 := q589 + q593
                  let q595 := HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632 q55
                  let q596 := q595 + HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  let q597 := q594 + (q596 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  have q598 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q587 _ q579)
                  let q599 := HeckeWeil.Money.scale 729465738223386131943311420592680147996184150015929016320000000000000000000000000000000000000000000072946573822338613194331142059268014799618415001600000000 1 + q74
                  let q600 := q599 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971456299096
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q601 := HeckeWeil.Money.scale 729465738223386131943311420592680147996184150015929016320000000000000000000000000000000000000000000072946573822338613194331142059268014799618415001600000000 1 + HeckeWeil.Money.scale 214370713600000000 q9
                  let q602 := q601 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971456299096
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q587 + q597
                  have q603 := HeckeWeil.Money.payScale 7098368 30200000000 (q600 + q587 + q597) q602 q9 q598
                  have q604 := HeckeWeil.Money.payRight _ _ _ q600 _ (@HeckeWeil.Money.payLeft 7098368 q581 _ q586 q18 (@HeckeWeil.Money.payRight 7098368 q580 _ _ q18 (@HeckeWeil.Money.payLeaf 7098368 7098368 q18)))
                  have q606 := HeckeWeil.Money.payLeaf 72946573822338613194331142059268014799618415001600000000 729465738223386131943311420592680147996184150015929016320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                  have q607 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971456299096
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q74 _ q606)
                  let q608 := HeckeWeil.Money.scale 14196736 q18
                  let q609 := HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632 (Real.log 1) + q608 + q586
                  have q610 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q609 _ q607)
                  let q611 := HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001600000000 1 + q74
                  let q612 := q611 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971456299096
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q613 := q612 + q609
                  let q614 := q613 + q597
                  have q615 := HeckeWeil.Money.payScale 72946573822338613194331142059268014799618415001592901632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q614
                    (q600 + q609 + q597) 1 q610
                  have q616 := HeckeWeil.Money.payLeaf 72946573822338613194331142059268014799618415001592901632 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                  have q617 := HeckeWeil.Money.payLeft _ _ _
                    (HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971456299096 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))) _ q616
                  have q618 := HeckeWeil.Money.payLeft _ _ _ q609 _ (HeckeWeil.Money.payRight _ _ _ q611 _ q617)
                  have q619 := HeckeWeil.Money.payScale 72946573822338613194331142059268014799618415001592901632 1 q614 (q611 + (HeckeWeil.Money.scale 145893147644677226388662284118536029599236830003185803264
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971456299096
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q609 + q597) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                    (HeckeWeil.Money.payLeft _ _ _ q597 _ q618)
                  have q621 := HeckeWeil.Money.payLeaf 72946573822338613194331142059268014799618415001592901632 72946573822338613194331142059268014799618415001592901632 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  have q622 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (HeckeWeil.Money.payRight _ _ _ q595 _ q621)
                  have q623 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payRight _ _ _ q594 _ q622)
                  have q625 := HeckeWeil.Money.payLeaf 72946573822338613194331142059268014799618415001592901632 72946573822338613194331142059268014799618415001592901632 (Real.log 1)
                  have q626 := HeckeWeil.Money.payLeft _ _ _ q586 _ (HeckeWeil.Money.payLeft _ _ _ q608 _ q625)
                  let q627 := q595 + HeckeWeil.Money.scale 145893147644677226388662284118536029599236830003185803264 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  let q628 := q627 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q629 := HeckeWeil.Money.payLeft _ _ _ (q594 + q628) _ (HeckeWeil.Money.payRight _ _ _ q612 _ q626)
                  have q631 := HeckeWeil.Money.payLeft _ _ _ q628 _ (@HeckeWeil.Money.payLeft 7098368 _ q589 q593 _ (@HeckeWeil.Money.payRight 7098368 _ _ q588 _ (@HeckeWeil.Money.payLeaf 0 7098368 _)))
                  let q632 := HeckeWeil.Money.scale 145893147644677226388662284118536029599236830003185803264 (Real.log 1) + q608
                  let q633 := q632 + q586
                  let q634 := q612 + q633
                  have q635 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                  have q636 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))) _ q635
                  let q637 := q588 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0)) + q593
                  have q638 := HeckeWeil.Money.payRight _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q636)
                  let q639 := q637 + (q627 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 7098368
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q640 := q634 + q639
                  have q641 := HeckeWeil.Money.payScale 7098368 1 (q634 + (q637 + q628)) q640 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q634 _ q638)
                  have q642 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0))
                  have q643 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))) _ q642
                  have q644 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q643
                  have q645 := HeckeWeil.Money.payRight _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q644)
                  have q646 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q641 (HeckeWeil.Money.payRight _ _ _ q634 _ q645)
                  have q650 := HeckeWeil.Money.payLeaf 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971456299096 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q651 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q650
                  have q652 := HeckeWeil.Money.payLeft _ _ _ q633 _ (HeckeWeil.Money.payRight _ _ _ q611 _ q651)
                  let q653 := q611 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971463397464
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q654 := q653 + q633
                  have q655 := HeckeWeil.Money.payScale 7098368 1 q640 (q654 + q639) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q639 _ q652)
                  have q656 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0))
                  have q657 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0))) _ q656
                  have q658 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q657
                  have q659 := HeckeWeil.Money.payRight _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q627 _ q658)
                  have q660 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q655 (HeckeWeil.Money.payRight _ _ _ q654 _ q659)
                  have q662 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))) _ (HeckeWeil.Money.payLeaf 0 7098368 q42)
                  let q663 := q627 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q664 := HeckeWeil.Money.payLeft _ _ _ q663 _ (HeckeWeil.Money.payLeft _ _ _ q593 _ q662)
                  have q665 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))
                  have q666 := HeckeWeil.Money.payLeft _ _ _ q593 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q665)
                  have q667 := HeckeWeil.Money.payRight _ _ _ q654 _ (HeckeWeil.Money.payLeft _ _ _ q663 _ q666)
                  let q668 := q172 + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 649 0))
                  have q669 := HeckeWeil.Money.payRight _ _ _ q668 _ (@HeckeWeil.Money.payLeft 7098368 q590 _ q592 q46 (@HeckeWeil.Money.payLeaf 7098368 7098368 q46))
                  have q670 := HeckeWeil.Money.payRight _ _ _ q654 _ (HeckeWeil.Money.payLeft _ _ _ q663 _ q669)
                  have q672 := HeckeWeil.Money.payLeaf 0 72946573822338613194331142059268014799618415001592901632 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q673 := HeckeWeil.Money.scale 14196736 q46
                  have q674 := HeckeWeil.Money.payRight _ _ _ q673 _ (HeckeWeil.Money.payLeft _ _ _ q591 _ q672)
                  let q675 := q258 + HeckeWeil.Money.scale 145893147644677226388662284118536029599236830003185803264 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                  let q676 := q675 + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q677 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payRight _ _ _ q668 _ q674)
                  have q678 := HeckeWeil.Money.payLeaf 0 72946573822338613194331142059268014799618415001592901632 q55
                  have q679 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 145893147644677226388662284118536029599236830003185803264 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q678
                  have q680 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ q679
                  have q681 := HeckeWeil.Money.payRight _ _ _ (q668 + (q673 + q592)) _ q680
                  have q682 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q654 _ q677) (HeckeWeil.Money.payRight _ _ _ q654 _ q681)
                  have q683 := HeckeWeil.Money.payLeaf 72946573822338613194331142059268014799618415001592901632 72946573822338613194331142059268014799618415001592901632 q53
                  have q684 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q683
                  have q685 := HeckeWeil.Money.payRight _ _ _ q668 _ (HeckeWeil.Money.payRight _ _ _ q673 _ q684)
                  have q686 := HeckeWeil.Money.payRight _ _ _ q654 _ (HeckeWeil.Money.payLeft _ _ _ q676 _ q685)
                  have q688 := HeckeWeil.Money.payRight _ _ _ q632 _ (@HeckeWeil.Money.payRight 7098368 _ q585 q582 q554 (@HeckeWeil.Money.payRight 7098368 _ q584 q583 q554 (@HeckeWeil.Money.payLeaf 0 7098368 q554)))
                  let q689 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 145893147644677226388662284118536029599236830003185803264 q53
                  let q690 := q668 + (q673 + q689)
                  let q691 := q690 + q676
                  have q692 := HeckeWeil.Money.payLeft _ _ _ q691 _ (HeckeWeil.Money.payRight _ _ _ q653 _ q688)
                  have q693 := HeckeWeil.Money.payLeaf 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971463397464 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q694 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q693
                  let q695 := HeckeWeil.Money.scale 0 q554
                  have q696 := HeckeWeil.Money.payLeft _ _ _ (q632 + (q582 + (q583 + q695))) _ (HeckeWeil.Money.payRight _ _ _ q611 _ q694)
                  have q697 := HeckeWeil.Money.payRight _ _ _ q632 _ (@HeckeWeil.Money.payRight 7098368 _ _ q582 q552 (@HeckeWeil.Money.payLeft 7098368 q583 _ q695 q552
                    (@HeckeWeil.Money.payLeaf 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 7098368 q552)))
                  let q698 := q611 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971470495832
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q699 := HeckeWeil.Money.payLeft _ _ _ q691 _ (HeckeWeil.Money.payRight _ _ _ q698 _ q697)
                  have q700 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q691 _ q696) q699
                  have q702 := HeckeWeil.Money.payLeaf 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971470495832 1052316414055663779491216705990594558563450879999897600000000000000000000000000000000000000000000000105231641405566377949121670599059455856345088000000000000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q703 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q702
                  let q704 := HeckeWeil.Money.scale 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793292323180 q552
                  let q705 := q582 + (q704 + q695)
                  let q706 := q632 + q705
                  have q707 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q611 _ q703)
                  let q708 := q611 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971470495832
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q706 + q691
                  have q709 := HeckeWeil.Money.payScale 105231641405566377949121670599059455856345087999989760000000000000000000000000000000000000000000000010523164140556637794912167059905945585634508800000000 10000 q708
                    (q698 + q706 + q691) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q691 _ q707)
                  have q710 := HeckeWeil.Money.payLeaf 72946573822338613194331142059268014799618415001600000000 729465738223386131943311420592680147996184150015929016320000000000000000000000000000000000000000000072946573822338613194331142059268014799618415001600000000 1
                  have q711 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971470495832
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q74 _ q710)
                  have q712 := HeckeWeil.Money.payLeft _ _ _ q691 _ (HeckeWeil.Money.payLeft _ _ _ q706 _ q711)
                  let q713 := HeckeWeil.Money.scale 729465738223386131943311420592680147996184150015929016320000000000000000000000000000000000000000000145893147644677226388662284118536029599236830003200000000 1 + q74
                  let q714 := q713 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971470495832
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q706
                  let q715 := q714 + q691
                  have q716 := HeckeWeil.Money.payScale 105231641405566377949121670599059455856345087999989760000000000000000000000000000000000000000000000010523164140556637794912167059905945585634508800000000 6932 q708 q715 1 q712
                  have q719 := HeckeWeil.Money.payRight _ _ _ q714 _ (@HeckeWeil.Money.payRight 7098368 _ q676 q690 _ (@HeckeWeil.Money.payRight 7098368 _ _ q675 _ (@HeckeWeil.Money.payLeft 7098368 _ _ _ _ q635)))
                  let q720 := q690 + (q675 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736
                    (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))))
                  let q721 := q714 + q720
                  have q722 := HeckeWeil.Money.payScale 1733 4096 q721 q715 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q719
                  have q723 := HeckeWeil.Money.payLeaf 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971470495832 32965126 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q724 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q723
                  have q725 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q713 _ q724)
                  let q726 := q713 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971503460958
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q727 := q726 + q706
                  have q728 := HeckeWeil.Money.payScale 1733 19022 q721 (q727 + q720) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q720 _ q725)
                  have q729 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ (HeckeWeil.Money.payRight _ _ _ q258 _ q621)
                  have q730 := HeckeWeil.Money.payRight _ _ _ q727 _ (HeckeWeil.Money.payRight _ _ _ q690 _ q729)
                  have q731 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632 (Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q678
                  have q732 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)))) _ q731
                  have q733 := HeckeWeil.Money.payRight _ _ _ q727 _ (HeckeWeil.Money.payRight _ _ _ q690 _ q732)
                  have q735 := HeckeWeil.Money.payRight _ _ _ q726 _ (@HeckeWeil.Money.payLeft 7098368 _ q632 q705 q18 (@HeckeWeil.Money.payRight 7098368 q580 q608 _ q18 (@HeckeWeil.Money.payLeaf 7098368 7098368 q18)))
                  let q736 := q596 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) + HeckeWeil.Money.scale 14196736 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0))))
                  have q737 := HeckeWeil.Money.payLeft _ _ _ (q690 + q736) _ q735
                  let q738 := HeckeWeil.Money.scale 145893147644677226388662284118536029599236830003185803264 (Real.log 1) + q580
                  let q739 := q738 + q705
                  let q740 := q726 + q739
                  have q741 := HeckeWeil.Money.payRight _ _ _ q740 _ (@HeckeWeil.Money.payLeft 7098368 q690 _ q736 q42 (@HeckeWeil.Money.payLeft 7098368 q668 q589 _ q42 (@HeckeWeil.Money.payLeft 7098368 q172 q588 _ q42
                    (HeckeWeil.Money.payLeaf 0 7098368 q42))))
                  have q742 := HeckeWeil.Money.payLeft _ _ _ q736 _ (@HeckeWeil.Money.payRight 7098368 _ _ q589 q46 (@HeckeWeil.Money.payLeft 7098368 q590 q673 q689 q46 (@HeckeWeil.Money.payLeaf 7098368 7098368 q46)))
                  have q743 := HeckeWeil.Money.payLeaf 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971503460958 7098368 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q744 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q743
                  have q745 := HeckeWeil.Money.payLeft _ _ _ q739 _ (HeckeWeil.Money.payRight _ _ _ q713 _ q744)
                  let q746 := q589 + (q590 + q689) + q736
                  let q747 := q713 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971510559326
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q748 := HeckeWeil.Money.payScale 7098368 1 (q740 + q746) (q747 + q739 + q746) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q746 _ q745)
                  have q749 := HeckeWeil.Money.payRight _ _ _ q704 _ (HeckeWeil.Money.payLeaf 0 7098368 q554)
                  have q750 := HeckeWeil.Money.payRight 7098368 (q704 + q695) (q704 + q584) q582 q554 q749
                  have q751 := HeckeWeil.Money.payRight _ _ _ q747 _ (HeckeWeil.Money.payRight _ _ _ q738 _ q750)
                  have q752 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q748 (HeckeWeil.Money.payLeft _ _ _ q746 _ q751)
                  have q754 := HeckeWeil.Money.payRight _ _ _ q738 _
                    (@HeckeWeil.Money.payRight 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 _ _ q582 q552
                    (@HeckeWeil.Money.payLeft 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 _ q704 q584 q552
                    (@HeckeWeil.Money.payLeaf 7098368 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 q552)))
                  have q755 := HeckeWeil.Money.payLeft _ _ _ q746 _ (HeckeWeil.Money.payRight _ _ _ q747 _ q754)
                  have q756 := HeckeWeil.Money.payLeaf 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971510559326 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999674329326641335984655814152073371994134694934347764982868420
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q757 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q756
                  let q758 := HeckeWeil.Money.scale 7098368 q552 + q584
                  let q759 := q738 + (q582 + q758)
                  have q760 := HeckeWeil.Money.payLeft _ _ _ q759 _ (HeckeWeil.Money.payRight _ _ _ q713 _ q757)
                  let q761 := q713 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 72609832569840800784893952713351024540878110719992934399999999999999999999999999999999999999999999357963529664348084035747899801790502722684299142736493427746
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q762 := HeckeWeil.Money.payScale 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 35 (q747 + q759 + q746)
                    (q761 + q759 + q746) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q746 _ q760)
                  have q763 := HeckeWeil.Money.payRight _ _ _ q761 _
                    (@HeckeWeil.Money.payRight 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 _ _ q738 q20
                    (@HeckeWeil.Money.payLeft 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 q582 _ q758 q20
                    (@HeckeWeil.Money.payLeaf 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990768070192146223889074735487012753561505187967794878126444 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793285224812 q20)))
                  have q764 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q762 (HeckeWeil.Money.payLeft _ _ _ q746 _ q763)
                  have q767 := HeckeWeil.Money.payRight _ _ _
                    (q761 + (q738 + (HeckeWeil.Money.scale 2104632828111327558982433411981189117126901759999795199999999999999999999999999999999999999999999981463193810470109164955139831966239108210757520588163351256 q20 + q758))) _
                    (@HeckeWeil.Money.payLeft 72946573822338613194331142059268014799618415001592901632 _ _ q736 q53 (@HeckeWeil.Money.payRight 72946573822338613194331142059268014799618415001592901632 _ _ q589 q53
                    (@HeckeWeil.Money.payRight 72946573822338613194331142059268014799618415001592901632 _ q689 q590 q53 q684)))
                  have q768 := HeckeWeil.Money.payRight _ _ _ q761 _ (@HeckeWeil.Money.payRight 72946573822338613194331142059268014799618415001592901632 _ _ q738 q20
                    (@HeckeWeil.Money.payLeft 72946573822338613194331142059268014799618415001592901632 _ _ q758 q20
                    (@HeckeWeil.Money.payLeaf 2104632828111327558982433411981189117126901759999795199999999999999999999999999999999999999999999981463193810470109164955139831966239108210757520588163351256 72946573822338613194331142059268014799618415001592901632 q20)))
                  let q769 := q589 + (q590 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q591)) + q736
                  let q771 := HeckeWeil.Money.scale 2104632828111327558982433411981189117126901759999795199999999999999999999999999999999999999999999981536140384292447778149470974025507123010375935589756252888 q20 + q758
                  have q772 := HeckeWeil.Money.payLeft _ _ _ q771 _ (@HeckeWeil.Money.payLeft 72946573822338613194331142059268014799618415001592901632 _ _ q580 _ q625)
                  have q773 := HeckeWeil.Money.payLeft _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q761 _ q772)
                  have q774 := HeckeWeil.Money.payLeaf 72609832569840800784893952713351024540878110719992934399999999999999999999999999999999999999999999357963529664348084035747899801790502722684299142736493427746 72946573822338613194331142059268014799618415001592901632
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q775 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q774
                  let q776 := q581 + q771
                  have q777 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payRight _ _ _ q713 _ q775)
                  let q778 := q713 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 72609832569840800784893952713351024540878110719992934399999999999999999999999999999999999999999999358036476238170422648942230943849770737483917557738086329378
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  let q779 := q778 + q776
                  have q780 := HeckeWeil.Money.payScale 72946573822338613194331142059268014799618415001592901632 1 (q761 + q776 + q769) (q779 + q769) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q769 _ q777)
                  have q781 := HeckeWeil.Money.payRight _ _ _ q779 _ (@HeckeWeil.Money.payLeft 72946573822338613194331142059268014799618415001592901632 _ q594 q736 _
                    (@HeckeWeil.Money.payRight 72946573822338613194331142059268014799618415001592901632 _ q593 q589 _ (@HeckeWeil.Money.payRight 72946573822338613194331142059268014799618415001592901632 _ q592 q590 _
                    (HeckeWeil.Money.payLeft _ _ _ q591 _ q672))))
                  have q783 := HeckeWeil.Money.payLeaf 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999674402273215158323269008483215431262149494552762766630030282 35778758077892568502701368003680214991157329919996518399999999999999999999999999999999999999999999683634203023012099379933747728418508587989364794971456299096
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q784 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q783
                  let q785 := HeckeWeil.Money.scale 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990841016765968562502269066629072021576304806382796478126444 q20
                  let q786 := q581 + (q785 + q758)
                  have q787 := HeckeWeil.Money.payLeft _ _ _ q786 _ (HeckeWeil.Money.payRight _ _ _ q713 _ q784)
                  let q788 := q594 + q736
                  let q789 := q713 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999674402273215158323269008483215431262149494552762766630030282
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q790 := HeckeWeil.Money.payScale 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793278126444 34 (q789 + q786 + q788)
                    (q778 + q786 + q788) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q788 _ q787)
                  have q791 := HeckeWeil.Money.payRight _ _ _ q778 _
                    (@HeckeWeil.Money.payRight 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793278126444 _ q771 q581 q20
                    (@HeckeWeil.Money.payLeft 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793278126444 q785 _ q758 q20
                    (@HeckeWeil.Money.payLeaf 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990841016765968562502269066629072021576304806382796478126444 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793278126444 q20)))
                  have q792 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q790 (HeckeWeil.Money.payLeft _ _ _ q788 _ q791)
                  have q793 := HeckeWeil.Money.payLeaf 7098368 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990695123618323885275880404344953485546705569552793278126444 q552
                  have q794 := HeckeWeil.Money.payRight _ _ _ q785 _ (HeckeWeil.Money.payLeft _ _ _ q584 _ q793)
                  have q795 := HeckeWeil.Money.payRight _ _ _ q789 _ (HeckeWeil.Money.payRight _ _ _ q581 _ q794)
                  have q796 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q9) 34
                  let q799 := q599 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971430030282
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                  have q800 := HeckeWeil.Money.payRight _ _ _ q799 _ (@HeckeWeil.Money.payRight 72946573822338613194331142059268014799618415001600000000 q586 _ q581 q20
                    (@HeckeWeil.Money.payLeft 72946573822338613194331142059268014799618415001600000000 q582 q785 q585 q20
                    (@HeckeWeil.Money.payLeaf 1052316414055663779491216705990594558563450879999897599999999999999999999999999999999999999999999990768070192146223889074735487012753561505187967794878126444 72946573822338613194331142059268014799618415001600000000 q20)))
                  have q801 := HeckeWeil.Money.payLeaf 729465738223386131943311420592680147996184150015929016320000000000000000000000000000000000000000000072946573822338613194331142059268014799618415001600000000 72946573822338613194331142059268014799618415001600000000 1
                  have q802 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971430030282
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q74 _ q801)
                  let q803 := q581 + (q785 + q585)
                  have q804 := HeckeWeil.Money.payLeft _ _ _ q788 _ (HeckeWeil.Money.payLeft _ _ _ q803 _ q802)
                  have q805 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q788 _ q800) q804
                  have q806 := HeckeWeil.Money.payLeaf 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999674402273215158323269008483215431262149494552762766630030282 9337161449259342488874386183586305894351157120204800000000
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q807 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q806
                  have q808 := HeckeWeil.Money.payLeft _ _ _ q803 _ (HeckeWeil.Money.payRight _ _ _ q713 _ q807)
                  let q809 := q789 + q803 + q788
                  have q810 := HeckeWeil.Money.payScale 72946573822338613194331142059268014799618415001600000000 128 q809 (q713 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971430030282
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q803 + q788) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q788 _ q808)
                  have q811 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q805 (HeckeWeil.Money.payNeg _ _ _ _ q810)
                  have q812 := HeckeWeil.Money.payScale 214370713600000000 340282366920938463463374607431768211456 (q799 + q587 + q788) q809 q403 q811
                  let q814 := q601 + (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971430030282
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q587
                  have q815 := HeckeWeil.Money.payRight _ _ _ q814 _ (@HeckeWeil.Money.payRight 7098368 _ q736 q594 _ (@HeckeWeil.Money.payRight 7098368 _ _ q596 _ (@HeckeWeil.Money.payRight 7098368 _ _ _ _ q657)))
                  let q816 := q814 + q597
                  have q817 := HeckeWeil.Money.payScale 1733 4096 q816 (q814 + q788) (Real.log (HeckeWeil.Money.NormLemma.qp 12 0)) q815
                  have q818 := HeckeWeil.Money.payLeaf 36831074491948232282192584709670809549720780799996415999999999999999999999999999999999999999999999683739434664417665757882869399017568043845709882971430030282 26268814 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q819 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72946573822338613194331142059268014799618415001592901632
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q818
                  have q820 := HeckeWeil.Money.payLeft _ _ _ q587 _ (HeckeWeil.Money.payRight _ _ _ q601 _ q819)
                  have q821 := HeckeWeil.Money.payScale 1733 15158 q816 q602 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q597 _ q820)
                  have q827 := fun (q547 : q413 = q414 → q459 = q460 → q39 = q39 → q40 = q40 → q57 = q464 → q57 ≤ q6 → 0 < q34 → q40 < q467 → HeckeWeil.Money.scale 17179869184 q9 < q6)
                    (q548 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q403 ≤ q9) (q549 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0))) (q550 : q53 ≤ q20) (q551 : q552 < HeckeWeil.Money.scale 35 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q20) (q553 : q554 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q552)
                    (q555 : 0 < q9) (q556 : q53 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q55) (q557 : 0 < q34) (q558 : q57 ≤ q6) (q559 : q18 < q42) (q560 : q42 = Real.log (HeckeWeil.Money.NormLemma.qp 649 0) + q46)
                    (q561 : 0 < q40) (q562 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q55) (q563 : HeckeWeil.Money.scale 4096
                    (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q564 : HeckeWeil.Money.scale 4096 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 12 0)) ≤ HeckeWeil.Money.scale 15158 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q565 : Real.log (HeckeWeil.Money.NormLemma.qp 25 0) = HeckeWeil.Money.scale 1 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 12 0)) (q566 : Real.log (HeckeWeil.Money.NormLemma.qp 649 0) = HeckeWeil.Money.scale 1 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 25 0)) (q567 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                    (q568 : Real.log 1 = 0) (q569 : Real.log (Real.exp
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                    (q570 : HeckeWeil.Money.scale 1
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                    (q571 : q57 = q464) (q572 : q40 = q40) (q573 : q39 = q39) (q574 : q459 = q460) (q575 : q413 = q414) (q576 : q18 = HeckeWeil.Money.scale 30200000000 q9) => have q605 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q603
                    (HeckeWeil.Money.payLeft _ _ _ q597 _ q604) (HeckeWeil.Money.flipEq _ _ q576) :); have q620 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q615 q619 (@HeckeWeil.Money.flipEq _ _ q570) :);
                    have q624 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q597 _ q618) q623 (@HeckeWeil.Money.flipEq _ _ q569) :); have q630 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (@HeckeWeil.Money.payZero 72946573822338613194331142059268014799618415001592901632 _) q629 (HeckeWeil.Money.flipEq _ _ q568) :); have q647 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (HeckeWeil.Money.payRight _ _ _ q634 _ q631) q646 (@HeckeWeil.Money.weakenEq _ _ q566) :); have q648 := (HeckeWeil.Money.stepLL _ _ _ q624 (HeckeWeil.Money.stepLL _ _ _ q630 q647) :);
                    have q649 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q605 q620) q648 :); have q661 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q634 _ q645) q660
                    (@HeckeWeil.Money.weakenEq _ _ q565) :); have q671 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q654 _ q664) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q667 q670)
                    (@HeckeWeil.Money.weakenEq q42 _ q560) :); have q687 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q682 q686 (@HeckeWeil.Money.flipEq q53 _ q556) :); have q701 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q692 q700
                    (@HeckeWeil.Money.weakenEq q554 _ q553) :); have q717 := (HeckeWeil.Money.stepLT _ _ _ q701 (HeckeWeil.Money.payLt _ _ _ _ _ _ q709 q716 q567) :); have q718 := (HeckeWeil.Money.stepLT _ _ _
                    (HeckeWeil.Money.stepLL _ _ _ q661 q671) (HeckeWeil.Money.stepLT _ _ _ q687 q717) :); have q734 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q722 q728 q563)
                    (HeckeWeil.Money.payLe _ _ _ _ _ _ q730 q733 q562) :); have q770 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q767 (HeckeWeil.Money.payLeft _ _ _ q769 _ q768) q550 :); have q782 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q773
                    (HeckeWeil.Money.payPlus _ _ _ _ _ _ q780 q781) q549 :); have q813 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q812 (@HeckeWeil.Money.payLeft 214370713600000000 _ _ q788 q9
                    (@HeckeWeil.Money.payLeft 214370713600000000 q799 _ q587 q9 (@HeckeWeil.Money.payLeft 214370713600000000 q599 q601 _ q9 q578))) q548 :); have q822 := (HeckeWeil.Money.stepLL _ _ _ q813
                    (HeckeWeil.Money.payLe _ _ _ _ _ _ q817 q821 q564) :); have q826 := (fun (q577 : q40 < q467) => have q753 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q740 _ q742) q752
                    (@HeckeWeil.Money.Bridge.cmpLt _ q40 q46 (HeckeWeil.Money.Bridge.right q40) _ q467 _ (@HeckeWeil.Money.Bridge.dyadic _ q38 q554 (@HeckeWeil.Money.Bridge.right q38) 1) q561 q577) :);
                    have q765 := (HeckeWeil.Money.stepTT _ _ _ q753 (HeckeWeil.Money.payLt _ _ _ _ _ _ q755 q764 q551) :); have q766 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q737 q741 q559) q765 :);
                    have q797 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 17179869184 q9) _ q796 _ _ _ (HeckeWeil.Money.Bridge.right q6) q555 (q547 q575 q574 q573 q572 q571 q558 q557 q577) :);
                    have q798 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q792 (HeckeWeil.Money.payLeft _ _ _ q788 _ q795) q797 :); have q823 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q770 q782)
                    (HeckeWeil.Money.stepTL _ _ _ q798 q822) :); have q824 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q734 q766) q823 :); have q825 := (HeckeWeil.Money.stepTT _ _ _
                    (HeckeWeil.Money.stepLT _ _ _ q649 q718) q824 :); (HeckeWeil.Money.crash _ q825 :) :); (HeckeWeil.Money.refuteLt _ _ q826 :)
                  have q837 := HeckeWeil.Money.payLeaf 171798690340000000000 211509811200 q9
                  let q838 := HeckeWeil.Money.scale 705032704 q37
                  let q839 := HeckeWeil.Money.scale 9999999925 q6
                  let q840 := q839 + HeckeWeil.Money.scale 1410065408 q38
                  have q841 := HeckeWeil.Money.payLeft _ _ _ q840 _ (HeckeWeil.Money.payLeft _ _ _ q838 _ q837)
                  let q842 := HeckeWeil.Money.scale 705032704 q39
                  let q843 := HeckeWeil.Money.scale 705032704 q34
                  let q844 := q842 + q843
                  let q845 := HeckeWeil.Money.scale 8589934517 q57
                  let q846 := HeckeWeil.Money.scale 705032704 q40 + q845
                  let q847 := q844 + q846
                  let q848 := HeckeWeil.Money.scale 171798690340000000000 q9
                  let q849 := q848 + q838
                  let q850 := q849 + q840 + q847
                  let q851 := HeckeWeil.Money.scale 171798690551509811200 q9 + q838
                  let q852 := q851 + q840 + q847
                  have q853 := HeckeWeil.Money.payScale 705032704 300 q850 q852 q9 (HeckeWeil.Money.payLeft _ _ _ q847 _ q841)
                  have q854 := HeckeWeil.Money.payLeft _ _ _ q847 _ (@HeckeWeil.Money.payLeft 705032704 q849 _ q840 q37 (@HeckeWeil.Money.payRight 705032704 q838 _ q848 q37 (@HeckeWeil.Money.payLeaf 705032704 705032704 q37)))
                  let q855 := q848 + HeckeWeil.Money.scale 1410065408 q37
                  let q856 := q855 + q840 + q847
                  have q857 := HeckeWeil.Money.payScale 705032704 1 q850 q856 q37 q854
                  have q859 := HeckeWeil.Money.payLeft _ _ _ q847 _ (@HeckeWeil.Money.payRight 705032704 _ q840 q855 q38 (@HeckeWeil.Money.payRight 705032704 _ _ q839 q38 (@HeckeWeil.Money.payLeaf 705032704 705032704 q38)))
                  let q860 := HeckeWeil.Money.scale 705032704 q38
                  let q861 := q855 + (q839 + q860) + q847
                  have q862 := HeckeWeil.Money.payScale 705032704 1 q861 q856 q38 q859
                  have q863 := HeckeWeil.Money.payLeft _ _ _ q847 _ (@HeckeWeil.Money.payRight 1410065408 _ _ q855 q6 (@HeckeWeil.Money.payLeft 1410065408 q839 _ q860 q6 (@HeckeWeil.Money.payLeaf 9999999925 1410065408 q6)))
                  have q864 := HeckeWeil.Money.payScale 705032704 2 q861 (q855 + (HeckeWeil.Money.scale 11410065333 q6 + q860) + q847) q6 q863
                  have q866 := HeckeWeil.Money.payRight _ _ _ q848 _ (HeckeWeil.Money.payLeaf 705032704 705032704 q37)
                  let q867 := HeckeWeil.Money.scale 0 q38
                  let q868 := HeckeWeil.Money.scale 11410065333 q6 + q867
                  have q869 := HeckeWeil.Money.payLeft _ _ _ q847 _ (HeckeWeil.Money.payLeft _ _ _ q868 _ q866)
                  have q870 := HeckeWeil.Money.payLeft _ _ _ q847 _ (@HeckeWeil.Money.payRight 705032704 q868 _ q855 q38 (@HeckeWeil.Money.payRight 705032704 q867 q860 _ q38 (@HeckeWeil.Money.payLeaf 0 705032704 q38)))
                  have q871 := HeckeWeil.Money.payLeft _ _ _ q843 _ (HeckeWeil.Money.payLeaf 705032704 705032704 q39)
                  let q872 := q849 + q868
                  have q873 := HeckeWeil.Money.payRight _ _ _ q872 _ (HeckeWeil.Money.payLeft _ _ _ q846 _ q871)
                  have q875 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1410065408 q39) _ (HeckeWeil.Money.payLeaf 0 705032704 q34)
                  have q876 := HeckeWeil.Money.payRight _ _ _ q872 _ (HeckeWeil.Money.payLeft _ _ _ q846 _ q875)
                  have q877 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 705032704 _ _ q872 q39 (@HeckeWeil.Money.payLeft 705032704 _ _ q846 q39 (@HeckeWeil.Money.payLeft 705032704 q842 _ _ q39
                    (HeckeWeil.Money.payLeaf 705032704 705032704 q39)))) q876
                  let q878 := q842 + HeckeWeil.Money.scale 0 q34
                  have q879 := HeckeWeil.Money.payRight _ _ _ q878 _ (@HeckeWeil.Money.payLeft 705032704 _ _ q845 q40 (@HeckeWeil.Money.payLeaf 705032704 705032704 q40))
                  let q882 := HeckeWeil.Money.scale 1410065408 q40
                  let q883 := q882 + q845
                  let q884 := q878 + q883
                  have q885 := HeckeWeil.Money.payLeft _ _ _ q884 _ (@HeckeWeil.Money.payLeft 171798690340000000000 _ q849 q868 q9 (@HeckeWeil.Money.payLeft 171798690340000000000 q74 q848 q838 q9
                    (@HeckeWeil.Money.payLeaf 0 171798690340000000000 q9)))
                  let q886 := q74 + q838
                  let q887 := q886 + q868
                  have q888 := HeckeWeil.Money.payScale 8589934517 20000000000 (q887 + q884) (q872 + q884) q9 q885
                  have q889 := HeckeWeil.Money.payLeaf 8589934517 8589934517 q57
                  have q890 := HeckeWeil.Money.payRight _ _ _ q878 _ (HeckeWeil.Money.payRight _ _ _ q882 _ q889)
                  have q892 := HeckeWeil.Money.payLeft _ _ _ q884 _ (@HeckeWeil.Money.payRight 8589934517 q868 _ q886 q6 (@HeckeWeil.Money.payLeft 8589934517 _ _ q867 q6 (@HeckeWeil.Money.payLeaf 11410065333 8589934517 q6)))
                  let q894 := q886 + (HeckeWeil.Money.scale 19999999850 q6 + q867)
                  have q895 := HeckeWeil.Money.payLeft _ _ _ q883 _ (@HeckeWeil.Money.payRight 705032704 _ q843 q842 q34 (HeckeWeil.Money.payLeaf 0 705032704 q34))
                  let q897 := q844 + q883
                  have q898 := HeckeWeil.Money.payLeft _ _ _ q897 _ (@HeckeWeil.Money.payRight 9999999925 _ _ q886 q6 (@HeckeWeil.Money.payLeft 9999999925 q839 _ q867 q6 (@HeckeWeil.Money.payLeaf 9999999925 9999999925 q6)))
                  let q899 := q839 + q867
                  have q900 := HeckeWeil.Money.payLeft _ _ _ q899 _ (@HeckeWeil.Money.payLeft 171798690551509811200 q74 _ q838 q9 (@HeckeWeil.Money.payLeaf 0 171798690551509811200 q9))
                  let q901 := q851 + q899
                  have q902 := HeckeWeil.Money.payScale 9999999925 17179869184 (q886 + q899 + q897) (q901 + q897) q9 (HeckeWeil.Money.payLeft _ _ _ q897 _ q900)
                  have q903 := HeckeWeil.Money.payRight _ _ _ q844 _ (@HeckeWeil.Money.payLeft 705032704 _ q882 q845 q40 (@HeckeWeil.Money.payLeaf 705032704 705032704 q40))
                  have q904 := HeckeWeil.Money.payRight _ _ _ q851 _ (@HeckeWeil.Money.payRight 1410065408 q867 _ q839 q38 (@HeckeWeil.Money.payLeaf 0 1410065408 q38))
                  have q905 := HeckeWeil.Money.payScale 705032704 2 (q901 + q847) q852 q38 (HeckeWeil.Money.payLeft _ _ _ q847 _ q904)
                  have q911 := fun (q828 : q413 = q414) (q829 : q459 = q460) (q830 : q39 = q39) (q831 : q40 = q40) (q832 : q57 = q464) (q833 : q57 ≤ q6) (q834 : 0 < q34) (q835 : q40 < q467) =>
                    have q858 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q853 q857 (HeckeWeil.Money.flipEq _ _ q828) :); have q865 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q862 q864 (HeckeWeil.Money.weakenEq _ _ q829) :);
                    have q874 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q869 q870) q873 (HeckeWeil.Money.flipEq _ _ q830) :); have q880 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q877
                    (HeckeWeil.Money.payRight _ _ _ q872 _ q879) (HeckeWeil.Money.flipEq _ _ q831) :); have q881 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q858 q865) (HeckeWeil.Money.stepLL _ _ _ q874 q880) :);
                    have q891 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q888 (HeckeWeil.Money.payRight _ _ _ q887 _ q890) (HeckeWeil.Money.flipEq _ _ q832) :); have q893 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (HeckeWeil.Money.payRight _ _ _ q887 _ q890) q892 q833 :); have q896 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 705032704 (q894 + q884)) (HeckeWeil.Money.payRight _ _ _ q894 _ q895) q834 :);
                    have q906 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q901 _ q903) q905 q835 :); have q910 := (fun (q836 : q6 ≤ HeckeWeil.Money.scale 17179869184 q9) =>
                    have q907 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q898 q902 q836) q906 :); have q908 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q891 q893)
                    (HeckeWeil.Money.stepTT _ _ _ q896 q907) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q881 q908) :) :); (HeckeWeil.Money.refuteLe _ _ q910 :)
                  have q912 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q918 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                  have q922 := fun (q913 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q914 : HeckeWeil.Money.scale 10000 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q916 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q913 :);
                    have q917 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                    (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q914 :); have q921 := (fun (q915 : HeckeWeil.Money.scale 2 (Real.log
                    (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q919 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                    (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q918 q915 :); have q920 := (HeckeWeil.Money.stepTT _ _ _ q916 (HeckeWeil.Money.stepTL _ _ _ q917 q919) :); (HeckeWeil.Money.crash _ q920 :) :);
                    (HeckeWeil.Money.refuteLe _ _ q921 :)
                  have q923 := HeckeWeil.Money.protectCut _ q922 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                  have q924 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                    (HeckeWeil.Money.Bridge.dyadic _ _ _ q912 1) HeckeWeil.Money.DB.onePos q923
                  have q925 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q9) 35
                  have q930 := fun (q926 : 0 < q38) => have q929 := (fun (q927 : q6 ≤ 0) => have q928 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q6) q927 :); (HeckeWeil.Money.absurdLe _ _ q928 q926 :) :);
                    (HeckeWeil.Money.refuteLe _ _ q929 :)
                  have q938 := HeckeWeil.Money.payLeft _ _ _ q459 _ (HeckeWeil.Money.payLeaf 0 2 q6)
                  let q939 := HeckeWeil.Money.scale 40000000000 q9
                  let q940 := HeckeWeil.Money.scale 40000000000 q14
                  let q941 := HeckeWeil.Money.scale 40000000000 q48
                  let q942 := q941 + HeckeWeil.Money.scale 2 q57
                  let q943 := q940 + q942
                  have q944 := HeckeWeil.Money.payLeft _ _ _ q943 _ (HeckeWeil.Money.payRight _ _ _ q939 _ q938)
                  let q945 := q939 + (q492 + q459) + q943
                  have q946 := HeckeWeil.Money.payScale 1 2 q945 (q939 + (q460 + q459) + q943) q6 q944
                  have q947 := HeckeWeil.Money.payLeft _ _ _ q943 _ (@HeckeWeil.Money.payRight 1 _ _ q939 q38 (@HeckeWeil.Money.payRight 1 q459 q467 q492 q38 (@HeckeWeil.Money.payLeaf 1 1 q38)))
                  let q948 := q492 + q467
                  let q949 := q939 + q948
                  let q950 := q949 + q943
                  let q952 := q74 + q948
                  have q953 := HeckeWeil.Money.payScale 2 20000000000 (q952 + q943) q950 q9 (@HeckeWeil.Money.payLeft 40000000000 _ q949 q943 q9 (@HeckeWeil.Money.payLeft 40000000000 q74 q939 q948 q9
                    (@HeckeWeil.Money.payLeaf 0 40000000000 q9)))
                  have q954 := HeckeWeil.Money.payRight _ _ _ q941 _ (HeckeWeil.Money.payLeaf 2 2 q57)
                  have q955 := HeckeWeil.Money.payRight _ _ _ q952 _ (HeckeWeil.Money.payRight _ _ _ q940 _ q954)
                  have q957 := HeckeWeil.Money.payLeaf 40000000000 40000000000 q48
                  have q958 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q57) _ q957
                  have q959 := HeckeWeil.Money.payRight _ _ _ q952 _ (HeckeWeil.Money.payRight _ _ _ q218 _ q958)
                  let q964 := q939 + (q460 + q467)
                  have q965 := HeckeWeil.Money.payZero 40000000000 (q964 + (q218 + q942))
                  have q966 := HeckeWeil.Money.payLeft _ _ _ q942 _ (HeckeWeil.Money.payLeaf 0 40000000000 q14)
                  have q968 := HeckeWeil.Money.payLeft _ _ _ q943 _ (@HeckeWeil.Money.payRight 1 _ _ q939 q38 (@HeckeWeil.Money.payRight 1 q459 q467 q460 q38 (@HeckeWeil.Money.payLeaf 1 1 q38)))
                  have q973 := fun (q931 : q459 = q460) (q932 : q57 = q464) (q933 : q48 = q14) (q934 : q48 ≤ q9) (q935 : q57 ≤ q6) (q936 : 0 < q14) => have q951 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q946
                    (HeckeWeil.Money.payScale 1 1 q945 q950 q38 q947) (HeckeWeil.Money.flipEq _ _ q931) :); have q956 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q953 q955 (HeckeWeil.Money.flipEq _ _ q932) :);
                    have q960 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40000000000 _ _ q952 q14 (@HeckeWeil.Money.payLeft 40000000000 q218 q940 _ q14 (@HeckeWeil.Money.payLeaf 0 40000000000 q14))) q959
                    (HeckeWeil.Money.flipEq _ _ q933) :); have q961 := (HeckeWeil.Money.stepLL _ _ _ q951 (HeckeWeil.Money.stepLL _ _ _ q956 q960) :); have q962 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q959
                    (@HeckeWeil.Money.payLeft 40000000000 q952 q949 _ q9 (@HeckeWeil.Money.payLeft 40000000000 q74 q939 q948 q9 (@HeckeWeil.Money.payLeaf 0 40000000000 q9))) q934 :); have q963 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (@HeckeWeil.Money.payRight 2 _ _ q949 q57 (@HeckeWeil.Money.payRight 2 q942 _ q218 q57 q954)) (@HeckeWeil.Money.payLeft 2 q949 _ _ q6 (@HeckeWeil.Money.payRight 2 q948 _ q939 q6
                    (@HeckeWeil.Money.payLeft 2 q492 q460 q467 q6 (HeckeWeil.Money.payLeaf 0 2 q6)))) q935 :); have q967 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q965 (HeckeWeil.Money.payRight _ _ _ q964 _ q966) q936 :); have q972 := (fun
                    (q937 : q38 ≤ 0) => have q969 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q968 (@HeckeWeil.Money.payZero 1 _) q937 :); have q970 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q962 q963)
                    (HeckeWeil.Money.stepTL _ _ _ q967 q969) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q961 q970) :) :); (HeckeWeil.Money.refuteLe _ _ q972 :)
                  have q974 := HeckeWeil.Money.protectCut _ q973 (HeckeWeil.Money.DB.mulScale 1 0 q6) (HeckeWeil.Money.DB.powLog q8 20000000000) (HeckeWeil.Money.DB.rpLog _ _ _ q222 q223) q341 q546 (HeckeWeil.Money.DB.mulPP _ _ q280 q288)
                  let q981 := HeckeWeil.Money.scale 34359738368 q9
                  let q982 := HeckeWeil.Money.scale 14359738368 q48
                  have q983 := HeckeWeil.Money.payRight _ _ _ q982 _ (HeckeWeil.Money.payLeaf 0 1 q57)
                  let q984 := HeckeWeil.Money.scale 14359738368 q14
                  let q985 := HeckeWeil.Money.scale 1 q6
                  let q986 := q981 + q985
                  have q987 := HeckeWeil.Money.payRight _ _ _ q986 _ (HeckeWeil.Money.payRight _ _ _ q984 _ q983)
                  let q988 := q982 + q105
                  let q989 := q984 + q988
                  let q990 := q986 + q989
                  let q991 := HeckeWeil.Money.scale 54359738368 q9 + q985
                  have q992 := HeckeWeil.Money.payScale 1 20000000000 q990 (q991 + q989) q9 (@HeckeWeil.Money.payLeft 20000000000 q986 _ _ q9 (@HeckeWeil.Money.payLeft 20000000000 q981 _ q985 q9
                    (@HeckeWeil.Money.payLeaf 34359738368 20000000000 q9)))
                  have q994 := HeckeWeil.Money.payRight _ _ _ q991 _ (@HeckeWeil.Money.payRight 14359738368 q988 _ q218 q48 (@HeckeWeil.Money.payLeft 14359738368 q982 _ q105 q48 (@HeckeWeil.Money.payLeaf 14359738368 14359738368 q48)))
                  let q998 := HeckeWeil.Money.scale 68719476736 q9 + q985
                  have q999 := HeckeWeil.Money.payZero 14359738368 (q998 + (q218 + q988))
                  have q1000 := HeckeWeil.Money.payLeft _ _ _ q988 _ (HeckeWeil.Money.payLeaf 0 14359738368 q14)
                  have q1001 := HeckeWeil.Money.payRight 14359738368 (q218 + q988) q989 q998 q14 q1000
                  have q1003 := HeckeWeil.Money.payLeaf 34359738368 34359738368 q9
                  have q1004 := HeckeWeil.Money.payLeft _ _ _ q989 _ (HeckeWeil.Money.payLeft _ _ _ q985 _ q1003)
                  have q1005 := HeckeWeil.Money.payScale 1 34359738368 q990 (q998 + q989) q9 q1004
                  have q1011 := fun (q975 : q57 = q464) (q976 : q48 = q14) (q977 : q48 ≤ q9) (q978 : 0 < q14) (q979 : q6 ≤ q57) => have q993 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q987 q992 (HeckeWeil.Money.weakenEq _ _ q975) :);
                    have q995 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 14359738368 _ q989 q991 q14 (@HeckeWeil.Money.payLeft 14359738368 q218 q984 q988 q14 (@HeckeWeil.Money.payLeaf 0 14359738368 q14))) q994
                    (HeckeWeil.Money.flipEq _ _ q976) :); have q996 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q994 (@HeckeWeil.Money.payLeft 14359738368 q991 _ _ q9 (@HeckeWeil.Money.payLeft 14359738368 _ _ q985 q9
                    (@HeckeWeil.Money.payLeaf 54359738368 14359738368 q9))) q977 :); have q997 := (HeckeWeil.Money.stepLL _ _ _ q993 (HeckeWeil.Money.stepLL _ _ _ q995 q996) :);
                    have q1002 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q999 q1001 q978 :); have q1007 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q986 _ q989 q6 (@HeckeWeil.Money.payRight 1 q985 q460 q981 q6
                    (@HeckeWeil.Money.payLeaf 1 1 q6))) q987 q979 :); have q1010 := (fun (q980 : q981 ≤ q6) => have q1006 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1005 (@HeckeWeil.Money.payLeft 1 q986 _ q989 q6
                    (@HeckeWeil.Money.payRight 1 q985 q460 q981 q6 (@HeckeWeil.Money.payLeaf 1 1 q6))) q980 :); have q1008 := (HeckeWeil.Money.stepTL _ _ _ q1002 (HeckeWeil.Money.stepLL _ _ _ q1006 q1007) :); (HeckeWeil.Money.crash _
                    (HeckeWeil.Money.stepLT _ _ _ q997 q1008) :) :); (HeckeWeil.Money.refuteLe _ _ q1010 :)
                  have q1012 := HeckeWeil.Money.protectCut _ q1011 (HeckeWeil.Money.DB.powLog q8 20000000000) (HeckeWeil.Money.DB.rpLog _ _ _ q222 q223) q341 (HeckeWeil.Money.DB.mulPP _ _ q280 q288) q365
                  have q1013 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q6) _ q981 _ q925 (HeckeWeil.Money.protectCut _ q930 q974) q1012
                  have q1014 := HeckeWeil.Money.LogConst.splitLog 649 24 1 25 rfl
                  have q1015 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                  let q1023 := q218 + q419
                  have q1024 := HeckeWeil.Money.payLeft _ _ _ q1023 _ (@HeckeWeil.Money.payRight 1 q413 _ q414 q37 (@HeckeWeil.Money.payLeaf 1 1 q37))
                  have q1029 := fun (q1017 : 0 < q14) (q1018 : q48 ≤ q9) (q1019 : q48 = q14) (q1020 : q413 = q414) => have q1022 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q428 (@HeckeWeil.Money.payLeft 300 q424 _ _ q9
                    (@HeckeWeil.Money.payLeft 300 q74 q414 _ q9 (@HeckeWeil.Money.payLeaf 0 300 q9))) q1018 :); have q1028 := (fun (q1021 : q37 < 0) => have q1025 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1024 (HeckeWeil.Money.payZero 1
                    (q422 + q1023)) q1021 :); have q1026 := (HeckeWeil.Money.stepTT _ _ _ q1025 (@HeckeWeil.Money.payLt 299 _ _ _ _ q14 (@HeckeWeil.Money.payZero 300 _) (@HeckeWeil.Money.payRight 300 q1023 q420 q422 q14 q427) q1017) :);
                    have q1027 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ q421 _ q414 q413 q423 q425 (@HeckeWeil.Money.flipEq q413 q414 q1020)) (@HeckeWeil.Money.payLe 300 _ _ _ q14 q48
                    (HeckeWeil.Money.payRight _ _ _ q424 _ q427) q428 (@HeckeWeil.Money.flipEq q48 q14 q1019))) (HeckeWeil.Money.stepLT _ _ _ q1022 q1026) :); (HeckeWeil.Money.crash _ q1027 :) :); (HeckeWeil.Money.refuteLt _ _ q1028 :)
                  have q1030 := HeckeWeil.Money.protectCut _ q1029 (HeckeWeil.Money.DB.mulPP _ _ q280 q288) q341 (HeckeWeil.Money.DB.rpLog _ _ _ q222 q223) (HeckeWeil.Money.DB.mulScale 299 0 q9)
                  have q1034 := HeckeWeil.Money.payLeaf 6850653424550099511383621537588897324535382016 6850653424550099511383621537588897324535382016 (Real.log 1)
                  have q1035 := HeckeWeil.Money.payLeft _ _ _ q31 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q1034)
                  let q1036 := q45 + q444 + q59
                  have q1037 := HeckeWeil.Money.payLeft _ _ _ q1036 _ (HeckeWeil.Money.payRight _ _ _ q446 _ q1035)
                  have q1038 := HeckeWeil.Money.payLeaf 98826506413013553251350570363371282812108800000000000000000000000000000000000000000000000000000000003031997216751255813751435498748230956675497984 6850653424550099511383621537588897324535382016
                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                  have q1039 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6850653424550099511383621537588897324535382016
                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q1038)
                  have q1040 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q1039)
                  have q1041 := HeckeWeil.Money.payScale 6850653424550099511383621537588897324535382016 1 (q446 + q32 + q1036) (q63 + q1036) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1036 _ q1040)
                  have q1042 := HeckeWeil.Money.payRight _ _ _ q47 _ (@HeckeWeil.Money.payRight 6850653424550099511383621537588897324535382016 _ _ q49 _ q256)
                  have q1043 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q45 _ q1042)
                  have q1044 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1041 (HeckeWeil.Money.payRight _ _ _ q63 _ q1043)
                  have q1045 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1037 q1044 q924
                  have q1049 := fun (q1 : ¬q7 ≤ Param.X u ^ (151 * Param.B)) => have q207 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q206 q1) :); have q208 := (HeckeWeil.Money.stepLT _ _ _
                    (HeckeWeil.Money.DB.evenNN q8 15100000000) q207 :); have q209 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q208) :); have q210 := (HeckeWeil.Money.stepLL _ _ _ q165
                    (HeckeWeil.Money.payLe _ _ _ _ _ _ q170 q179 q209) :); have q255 := (HeckeWeil.Money.stepLL _ _ _ q154 (HeckeWeil.Money.stepLL _ _ _ q210 q254) :); have q352 := (HeckeWeil.Money.DB.logPosLt _ _
                    (HeckeWeil.Money.DB.evenPos _ 30200000000 q242) q207 :); have q353 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q348) q351 q352 :); have q1016 := (HeckeWeil.Money.protectCut _ q827
                    (HeckeWeil.Money.protectCut _ q911) q437 q924 q389 q1013 (HeckeWeil.Money.DB.mulLogP _ _ q974) (HeckeWeil.Money.protectCut _ q411 q436) q289 q252 q546 q352 (HeckeWeil.Money.DB.mulLogP _ _ q208)
                    (HeckeWeil.Money.protectCut _ q456 q208) (@HeckeWeil.Money.DB.logPosLe _ q13 (@Real.exp_pos _) q287) q326 q315 (HeckeWeil.Money.LogConst.splitLog 25 1 1 12 rfl) q1014 HeckeWeil.Money.LogConst.upper Real.log_one
                    (@Real.log_exp _) q1015 (HeckeWeil.Money.DB.powLog q8 20000000000) (HeckeWeil.Money.NormLemma.rr q40) (HeckeWeil.Money.NormLemma.rr q39) (HeckeWeil.Money.DB.mulScale 1 0 q6) (HeckeWeil.Money.DB.mulScale 299 0 q9)
                    (HeckeWeil.Money.DB.powLog q8 30200000000) :); have q1031 := (HeckeWeil.Money.protectCut _ q545 (HeckeWeil.Money.DB.mulScale 299 0 q9) (HeckeWeil.Money.DB.mulScale 1 0 q6) (HeckeWeil.Money.NormLemma.rr q39)
                    (HeckeWeil.Money.NormLemma.rr q40) (HeckeWeil.Money.DB.powLog q8 20000000000) q546 q1016 q1030 :); have q1032 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q40) _ q470 _
                    (@HeckeWeil.Money.Bridge.dyadic _ q34 q35 (@HeckeWeil.Money.Bridge.right q34) 2) (HeckeWeil.Money.protectCut _ q456 q208) q1031 :); have q1033 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                    (HeckeWeil.Money.payRight _ _ _ q440 _ q439) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q448 q451) q1032 :); have q1046 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q390 q438)
                    (HeckeWeil.Money.stepLT _ _ _ q1033 q1045) :); have q1047 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q353 q369) q1046 :); have q1048 := (HeckeWeil.Money.stepLT _ _ _
                    (HeckeWeil.Money.stepLL _ _ _ q125 q255) (HeckeWeil.Money.stepTT _ _ _ q344 q1047) :); (HeckeWeil.Money.crash _ q1048 :)
                  exact byContradiction q1049))
  apply (mul_le_mul_of_nonneg_left hb hj).trans
  (set_option backward.isDefEq.respectTransparency false in
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 648)
   let q7 := Param.X u ^ 33
   let q8 := Option.elim none q7 fun (x : Fin (Param.cap u)) => Param.X u ^ (OfNat.ofNat (nat_lit 151) * Param.B)
   have q9 := @Option.elim.eq_2 (Fin (Param.cap u)) ℝ q7 (fun x => Param.X u ^ (151 * Param.B))
   have q10 := @congrArg _ (ℝ → Prop) _ _ LE.le (@congrArg _ ℝ _ _ (HMul.hMul j) q9)
   let q11 := n * (s * Param.X u ^ 38)
   have q12 := @id ((j * q8 ≤ n * share u s none) = (j * q7 ≤ q11)) (congrFun' q10 q11)
   let q14 : ℝ := Nat.cast (Param.r u)
   let q15 := Real.log q14
   have q16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1) _
     (HeckeWeil.Money.payLeaf 0 269737984 q15)
   have q17 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) _ q16
   let q18 := q14 ^ 38
   let q19 := Real.log q18
   let q20 := HeckeWeil.Money.scale 7098368 q19
   let q21 := s * n
   let q22 := Real.log q21
   let q23 := HeckeWeil.Money.scale 7098368 q22
   let q24 := Real.log (q18 * q21)
   let q25 := HeckeWeil.Money.scale 7098368 q24
   let q26 := q23 + q25
   let q27 := q20 + q26
   let q28 := q14 ^ 33
   let q29 := Real.log q28
   let q30 := HeckeWeil.Money.scale 7098368 q29
   let q31 := q28 * j
   let q32 := Real.log q31
   let q33 := HeckeWeil.Money.scale 7098368 q32 + HeckeWeil.Money.scale 7098368 (Real.log j)
   let q34 := q30 + q33
   let q35 := q27 + q34
   let q36 := Real.log q15
   let q37 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082519040 q36
   let q38 := HeckeWeil.Money.NormLemma.qp 99 0 * q15
   let q39 := Real.log q38
   let q40 := HeckeWeil.Money.scale 35491840 q39 + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q41 := q37 + q40
   let q42 := q38 ^ 5
   let q43 := Real.log q42
   let q44 := HeckeWeil.Money.scale 7098368 q43
   let q45 := q42 * q21
   let q46 := HeckeWeil.Money.scale 7098368 (Real.log q45)
   let q47 := HeckeWeil.Money.NormLemma.qp 1 0 * q45
   let q48 := Real.log q47
   let q49 := q46 + HeckeWeil.Money.scale 7098368 q48
   let q50 := q44 + q49
   let q51 := q41 + q50
   let q52 : ℝ := Nat.cast u.t
   let q53 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q52
   let q54 := Real.log q53
   let q55 := HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 q54
   let q56 := Real.log q52
   let q57 := HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 q56
   let q58 := q55 + q57
   let q59 := HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q58
   let q60 := q59 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 35491840 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q61 := q51 + q60
   have q62 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q17)
   let q63 := HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1 + HeckeWeil.Money.scale 0 q15 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)))
   let q64 := HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1 + HeckeWeil.Money.scale 269737984 q15
   let q65 := q64 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q35 + q61
   have q66 := HeckeWeil.Money.payScale 7098368 38 (q63 + q35 + q61) q65 q15 q62
   have q67 := HeckeWeil.Money.payLeft _ _ _ q34 _ (@HeckeWeil.Money.payLeft 7098368 q20 _ q26 q19 (@HeckeWeil.Money.payLeaf 7098368 7098368 q19))
   have q68 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payRight _ _ _ q63 _ q67)
   have q69 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q14 38)
   have q70 := HeckeWeil.Money.payLeft _ _ _ q33 _ (HeckeWeil.Money.payLeaf 0 7098368 q29)
   let q71 := HeckeWeil.Money.scale 14196736 q19
   let q72 := q71 + q26
   have q73 := HeckeWeil.Money.payRight _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q72 _ q70)
   have q74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1) _
     (HeckeWeil.Money.payLeaf 0 234246144 q15)
   have q75 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) _ q74
   let q76 := q72 + (HeckeWeil.Money.scale 0 q29 + q33)
   have q77 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q75)
   let q78 := HeckeWeil.Money.scale 234246144 q15
   let q79 := HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1 + q78
   let q80 := q79 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q76
   have q81 := HeckeWeil.Money.payScale 7098368 33 (q63 + q76 + q61) (q80 + q61) q15 q77
   have q82 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q14 33)
   have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q73) q81 q82
   have q84 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q66 q68 q69) q83
   have q85 := HeckeWeil.Money.payLeft _ _ _ q60 _ (@HeckeWeil.Money.payRight 7098368 _ q50 q41 q43 (@HeckeWeil.Money.payLeft 7098368 _ q44 q49 q43 (@HeckeWeil.Money.payLeaf 0 7098368 q43)))
   let q86 := HeckeWeil.Money.scale 0 q43
   let q87 := q86 + q49
   have q88 := HeckeWeil.Money.payLeft _ _ _ q87 _ (@HeckeWeil.Money.payRight 35491840 q40 _ q37 q39 (@HeckeWeil.Money.payLeft 35491840 _ _ _ q39 (@HeckeWeil.Money.payLeaf 35491840 35491840 q39)))
   have q89 := HeckeWeil.Money.payRight _ _ _ q80 _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q88)
   let q90 := HeckeWeil.Money.scale 70983680 q39
   let q91 := q37 + (q90 + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) + q87
   let q92 := q91 + q60
   let q93 := q80 + q92
   have q94 := HeckeWeil.Money.payScale 7098368 5 (q80 + (q41 + q87 + q60)) q93 q39 q89
   have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q80 _ q85) q94 (@HeckeWeil.Money.weakenEq q43 _ (@HeckeWeil.Money.DB.powLog q38 5))
   have q96 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082519040 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q97 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1))) _
     (HeckeWeil.Money.payLeft _ _ _ q78 _ q96)
   have q98 := HeckeWeil.Money.payLeft _ _ _ q92 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q97)
   let q99 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082519040 1 + q78
   let q100 := q99 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q76
   let q101 := q100 + q92
   have q102 := HeckeWeil.Money.payScale 12077247321579240595087937427031128278047027200 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q101 q93 1 q98
   have q103 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278047027200 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q104 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)) _ q103
   have q105 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q104)
   have q106 := HeckeWeil.Money.payScale 12077247321579240595087937427031128278047027200 1 q101 (q99 + (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q76 + q92) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q92 _ q105)
   have q107 := HeckeWeil.Money.payLe _ _ _ _ _ _ q102 q106 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q108 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278047027200 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q108
   have q110 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q109)
   have q111 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q105) (HeckeWeil.Money.payRight _ _ _ q100 _ q110) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q112 := HeckeWeil.Money.stepLL _ _ _ q95 (HeckeWeil.Money.stepLL _ _ _ q107 q111)
   have q113 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 12077247321579240595087937427031128278011535360
     (Real.log 1)
   have q114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q113
   have q115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q114
   have q116 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q115)
   let q117 := q59 + (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 35491840 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q118 := HeckeWeil.Money.payLeft _ _ _ (q91 + q117) _ q116
   have q119 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 12077247321579240595087937427031128278011535360 _) q118 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q120 := HeckeWeil.Money.payLeaf 0 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q121 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q90 _ q120)
   have q122 := HeckeWeil.Money.payLeft _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q121)
   let q123 := q99 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109753390562
     (Real.log 1))) + q76
   have q124 := HeckeWeil.Money.payLeaf 35491840 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q124
   have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q125
   let q127 := q37 + (q90 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q128 := q127 + q87
   have q129 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q126)
   let q130 := q59 + (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q131 := q128 + q130
   let q132 := q123 + q131
   have q133 := HeckeWeil.Money.payScale 35491840 1 (q123 + (q128 + q117)) q132 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q123 _ q129)
   have q134 := HeckeWeil.Money.payLeaf 35491840 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q134
   have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q135
   have q137 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q136)
   have q138 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q133 (HeckeWeil.Money.payRight _ _ _ q123 _ q137)
   have q139 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q123 _ q122) q138 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q140 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109753390562 (Real.log 1)) _ q140
   have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q141
   have q143 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q142)
   have q144 := HeckeWeil.Money.payScale 35491840 2 q132 (q99 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426618183680
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109753390562
     (Real.log 1))) + q76 + q131) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q131 _ q143)
   have q145 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109753390562 35491840 (Real.log 1)
   have q146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426618183680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q145
   have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q146
   have q148 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q147)
   have q149 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q144 (HeckeWeil.Money.payLeft _ _ _ q131 _ q148)
   have q150 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q123 _ q137) q149 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q151 := HeckeWeil.Money.stepLL _ _ _ q119 (HeckeWeil.Money.stepLL _ _ _ q139 q150)
   have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log j)) _ (HeckeWeil.Money.payLeaf 0 7098368 q32)
   have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q29) _ q152
   let q154 := q99 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426618183680
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)))
   have q155 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q72 _ q153)
   let q156 := HeckeWeil.Money.scale 0 q32
   let q157 := q156 + HeckeWeil.Money.scale 7098368 (Real.log j)
   have q158 := HeckeWeil.Money.payLeft _ _ _ q157 _ (HeckeWeil.Money.payLeaf 0 7098368 q29)
   have q159 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q72 _ q158)
   have q160 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log j)
   have q161 := HeckeWeil.Money.payRight _ _ _ q30 _ (HeckeWeil.Money.payRight _ _ _ q156 _ q160)
   have q162 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q72 _ q161)
   have q163 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q131 _ q159) (HeckeWeil.Money.payLeft _ _ _ q131 _ q162)
   have q164 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ hs) hn
   have q165 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q14 19) q164
   have q166 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.NormLemma.qp_nat 32)
   have q167 := HeckeWeil.Money.NormLemma.tr _ _ _ q166 (HeckeWeil.Money.NormLemma.rpnat q14 32)
   have q168 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 33)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 33) q167
   have q169 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr j) q168
   have q170 := HeckeWeil.Money.NormLemma.tr _ _ _ q169 (HeckeWeil.Money.NormLemma.ticomm j q28)
   have q171 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.NormLemma.qp_nat 37)
   have q172 := HeckeWeil.Money.NormLemma.tr _ _ _ q171 (HeckeWeil.Money.NormLemma.rpnat q14 37)
   have q173 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 38)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 38) q172
   have q174 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q173
   have q175 := HeckeWeil.Money.NormLemma.tr _ _ _ q174 (HeckeWeil.Money.NormLemma.ticomm s q18)
   have q176 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr n) q175
   have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ q176 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm n _) (@HeckeWeil.Money.NormLemma.tiass q18 s n))
   have q182 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payRight 7098368 _ q49 q86 q48 (@HeckeWeil.Money.payRight 7098368 _ _ q46 q48 (@HeckeWeil.Money.payLeaf 0 7098368 q48)))
   let q183 := q30 + (q156 + HeckeWeil.Money.scale 14196736 (Real.log j))
   let q184 := q72 + q183
   have q185 := HeckeWeil.Money.payRight _ _ _ (q154 + q184) _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q182)
   have q186 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426618183680 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)) _ q186
   have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q187
   have q189 := HeckeWeil.Money.payLeft _ _ _ q184 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q188)
   let q190 := q46 + HeckeWeil.Money.scale 0 q48
   have q191 := HeckeWeil.Money.payLeft _ _ _ (q127 + (q86 + q190) + q130) _ q189
   have q192 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payRight 7098368 q190 _ q86 _ (@HeckeWeil.Money.payLeft 7098368 q46 _ _ _ (@HeckeWeil.Money.payLeaf 7098368 7098368 _)))
   let q193 := q99 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426625282048
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)))
   let q194 := q193 + q184
   have q195 := HeckeWeil.Money.payRight _ _ _ q194 _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q192)
   have q201 := fun (q196 : 0 < q31) (q197 : 0 ≤ q28) => have q200 := (fun (q198 : j ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q197 q198) q196 :); (HeckeWeil.Money.refuteLe _ _ q200 :)
   have q202 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q14)
   have q203 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q14 16) q202
   have q204 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q15) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q205 := HeckeWeil.Money.NormLemma.ticomm q15 (HeckeWeil.Money.NormLemma.qp 99 0)
   have q206 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q204 q205) (HeckeWeil.Money.NormLemma.qp_nat 4)
   have q207 := HeckeWeil.Money.NormLemma.tr _ _ _ q206 (HeckeWeil.Money.NormLemma.rpnat q38 4)
   have q208 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q15 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5)))) _ (HeckeWeil.Money.Translate.rpowN (Param.L u) 5) q207
   have q209 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q208
   have q210 := HeckeWeil.Money.NormLemma.tr _ _ _ q209 (HeckeWeil.Money.NormLemma.ticomm s q42)
   have q211 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr n) q210
   have q212 := HeckeWeil.Money.NormLemma.tr _ _ _ q211 (@HeckeWeil.Money.NormLemma.tr _ _ q45 (@HeckeWeil.Money.NormLemma.ticomm n _) (@HeckeWeil.Money.NormLemma.tiass q42 s n))
   have q213 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q212
   have q214 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr j) q213
   have q218 := HeckeWeil.Money.payLeft _ _ _ q130 _ (@HeckeWeil.Money.payRight 7098368 _ _ q127 q43 (@HeckeWeil.Money.payLeft 7098368 q86 q44 q190 q43 (@HeckeWeil.Money.payLeaf 0 7098368 q43)))
   have q219 := HeckeWeil.Money.payLeft _ _ _ q25 _ (HeckeWeil.Money.payLeaf 7098368 7098368 q22)
   have q220 := HeckeWeil.Money.payLeft _ _ _ q183 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q219)
   let q221 := q44 + q190
   have q222 := HeckeWeil.Money.payLeft _ _ _ (q127 + q221 + q130) _ (HeckeWeil.Money.payRight _ _ _ q193 _ q220)
   have q223 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q194 _ q218) q222
   have q228 := fun (q224 : 0 < q47) => have q227 := (fun (q225 : q45 ≤ 0) => have q226 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q45) q225 :); (HeckeWeil.Money.absurdLe _ _ q226 q224 :) :);
     (HeckeWeil.Money.refuteLe _ _ q227 :)
   have q233 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 35491840 35491840 q39)
   have q234 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q37 _ q233)
   let q235 := q193 + (q71 + (HeckeWeil.Money.scale 14196736 q22 + q25) + q183)
   have q236 := HeckeWeil.Money.payRight _ _ _ q235 _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q234)
   have q237 := HeckeWeil.Money.payLeft _ _ _ q130 _ (@HeckeWeil.Money.payLeft 35491840 _ q41 q221 _ (@HeckeWeil.Money.payRight 35491840 _ q40 q37 _ (@HeckeWeil.Money.payRight 35491840 _ _ _ _ q120)))
   have q238 := HeckeWeil.Money.payLeft _ _ _ q130 _ (@HeckeWeil.Money.payLeft 35491840 q41 _ q221 q36 (@HeckeWeil.Money.payLeft 35491840 q37 _ q40 q36
     (@HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082519040 35491840 q36)))
   have q239 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q235 _ q237) (HeckeWeil.Money.payRight _ _ _ q235 _ q238)
   have q244 := fun (q240 : 0 < q42) => have q243 := (fun (q241 : q38 ≤ 0) => have q242 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame q38 2) q241 :); (HeckeWeil.Money.absurdLe _ _ q242 q240 :) :);
     (HeckeWeil.Money.refuteLe _ _ q243 :)
   have q250 := fun (q245 : 0 < q45) (q246 : 0 ≤ q21) => have q249 := (fun (q247 : q42 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q247 q246) q245 :); (HeckeWeil.Money.refuteLe _ _ q249 :)
   have q254 := HeckeWeil.Money.payLeft _ _ _ q26 _ (HeckeWeil.Money.payLeaf 7098368 7098368 q19)
   have q255 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payLeft _ _ _ q183 _ q254)
   let q256 := HeckeWeil.Money.scale 12077247321579240595087937427031128278118010880 q36 + q40
   let q257 := q256 + q221
   let q258 := q257 + q130
   have q259 := HeckeWeil.Money.payLeft _ _ _ q258 _ (HeckeWeil.Money.payRight _ _ _ q193 _ q220)
   have q260 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q258 _ q255) q259
   have q261 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payLeaf 7098368 7098368 q24)
   have q262 := HeckeWeil.Money.payLeft _ _ _ q183 _ (HeckeWeil.Money.payRight _ _ _ q20 _ q261)
   have q263 := HeckeWeil.Money.payLeft _ _ _ q258 _ (HeckeWeil.Money.payRight _ _ _ q193 _ q262)
   have q264 := HeckeWeil.Money.DB.rpPos _ q52 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q265 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q52)
   have q266 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q265
   have q267 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q266
   have q268 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q267
   have q269 := HeckeWeil.Money.Translate.yes _ _ q268 (Param.r_eq u)
   have q270 := HeckeWeil.Money.stepTL _ _ _ q264 (HeckeWeil.Money.flipEq _ _ q269)
   have q276 := fun (q271 : 0 < q45) (q272 : 0 ≤ q42) => have q275 := (fun (q273 : q21 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q272 q273) q271 :); (HeckeWeil.Money.refuteLe _ _ q275 :)
   have q280 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 12077247321579240595087937427031128278047027200
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q281 := HeckeWeil.Money.scale 0 q56
   have q282 := HeckeWeil.Money.payLeft _ _ _ (q55 + q281) _ q280
   have q283 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q282
   let q284 := q20 + (q23 + HeckeWeil.Money.scale 14196736 q24)
   let q285 := q284 + q183
   let q286 := q193 + q285
   have q287 := HeckeWeil.Money.payRight _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q257 _ q283)
   have q288 := HeckeWeil.Money.payLeaf 0 12077247321579240595087937427031128278047027200 q56
   have q289 := HeckeWeil.Money.payRight 12077247321579240595087937427031128278047027200 (q55 + q281) q58
     (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q56
     (HeckeWeil.Money.payRight _ _ _ q55 _ q288)
   have q290 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q289
   have q291 := HeckeWeil.Money.payRight _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q257 _ q290)
   have q292 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278047027200 12077247321579240595087937427031128278047027200 q54
   have q293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q292)
   have q294 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q293
   have q295 := HeckeWeil.Money.payRight _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q257 _ q294)
   let q297 := HeckeWeil.Money.scale 1 q38
   let q298 := HeckeWeil.Money.scale 100 q15
   let q300 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q52)
   let q304 := HeckeWeil.Money.scale 0 q38
   let q305 := HeckeWeil.Money.scale 100 q53
   let q306 := q305 + HeckeWeil.Money.scale 100 q300
   let q307 := q298 + q304 + q306
   have q308 := HeckeWeil.Money.payScale 1 1 q307 (q298 + q297 + q306) q38 (@HeckeWeil.Money.payLeft 1 _ _ _ q38 (@HeckeWeil.Money.payRight 1 _ q297 q298 q38 (@HeckeWeil.Money.payLeaf 0 1 q38)))
   let q309 := HeckeWeil.Money.scale 200 q15 + q304
   have q310 := HeckeWeil.Money.payScale 1 100 q307 (q309 + q306) q15 (@HeckeWeil.Money.payLeft 100 _ _ q306 q15 (@HeckeWeil.Money.payLeft 100 q298 _ q304 q15 (@HeckeWeil.Money.payLeaf 100 100 q15)))
   have q312 := HeckeWeil.Money.payRight _ _ _ q305 _ (HeckeWeil.Money.payLeaf 0 100 q300)
   let q313 := HeckeWeil.Money.scale 0 q300
   have q314 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payLeaf 100 100 q53)
   let q316 := HeckeWeil.Money.scale 200 q53 + q313
   have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q15) _ (HeckeWeil.Money.payLeaf 0 1 q38)
   have q323 := fun (q296 : q297 = q298) (q299 : q300 = q53) (q301 : 0 < q38) (q302 : q15 ≤ q300) => have q311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q308 q310 (HeckeWeil.Money.weakenEq _ _ q296) :);
     have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q309 _ q312) (HeckeWeil.Money.payRight _ _ _ q309 _ q314) (HeckeWeil.Money.weakenEq _ _ q299) :); have q318 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payZero 1 (q309 + q316)) (HeckeWeil.Money.payLeft _ _ _ q316 _ q317) q301 :); have q319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q15 (@HeckeWeil.Money.payLeft 100 q298 _ q297 q15
     (@HeckeWeil.Money.payLeaf 100 100 q15))) (@HeckeWeil.Money.payRight 100 _ q306 _ q300 q312) q302 :); have q322 := (fun (q303 : q53 ≤ 0) => have q320 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q53 _
     (@HeckeWeil.Money.payRight 100 _ q316 _ q53 q314) (@HeckeWeil.Money.payZero 100 _) q303) q319 :); have q321 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q311 q315) (HeckeWeil.Money.stepTL _ _ _ q318 q320) :);
     (HeckeWeil.Money.crash _ q321 :) :); (HeckeWeil.Money.refuteLe _ _ q322 :)
   have q324 := HeckeWeil.Money.NormLemma.ticomm q52 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q325 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q326 := HeckeWeil.Money.DB.logPosLe _ _ q270 (HeckeWeil.Money.weakenEq _ _ q269)
   have q331 := HeckeWeil.Money.payLeaf 78082048 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)) _ q331
   have q333 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q332
   have q334 := HeckeWeil.Money.payLeft _ _ _ q285 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q333)
   let q335 := HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 q54
   let q336 := HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q335 + q281)
   let q337 := q257 + (q336 + (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q338 := q99 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402
     (Real.log 1))) + q285 + q337
   have q339 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426496000000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720 10000 q338 (q286 + q337) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q337 _ q334)
   have q340 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082519040 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1
   have q341 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1))) _
     (HeckeWeil.Money.payLeft _ _ _ q78 _ q340)
   have q342 := HeckeWeil.Money.payLeft _ _ _ q337 _ (HeckeWeil.Money.payLeft _ _ _ q285 _ q341)
   let q343 := HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080 1 + q78
   let q344 := q343 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)))
   let q345 := q344 + q285
   have q346 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426496000000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720 6932 q338 (q345 + q337) 1 q342
   have q347 := HeckeWeil.Money.payLt _ _ _ _ _ _ q339 q346 HeckeWeil.Money.LogConst.upper
   have q348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q108
   have q349 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q336 _ q348)
   have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q335 _ q288)
   have q351 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q350
   have q352 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payRight _ _ _ q257 _ q351)
   have q353 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q354 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q355 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q354
   have q356 := HeckeWeil.Money.NormLemma.tr _ _ _ q355 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q357 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q356
   have q358 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q357) (HeckeWeil.Money.NormLemma.rr q52)
   have q359 := HeckeWeil.Money.Translate.yes _ _ q358 (Param.t_big u)
   have q360 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q359
   have q361 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q345 _ q349) q352 q360
   have q362 := HeckeWeil.Money.payRight _ _ _ q44 _ (@HeckeWeil.Money.payRight 7098368 _ _ q46 q48 (@HeckeWeil.Money.payLeaf 0 7098368 q48))
   let q363 := q335 + q57
   let q364 := HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q363 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q365 := HeckeWeil.Money.payLeft _ _ _ q364 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q362)
   let q366 := q30 + q157
   have q367 := HeckeWeil.Money.payRight _ _ _ (q344 + (q284 + q366)) _ q365
   let q372 := q256 + q50
   let q373 := q372 + q364
   have q374 := HeckeWeil.Money.payLeft _ _ _ q373 _ (@HeckeWeil.Money.payRight 7098368 _ q35 q344 q32 (@HeckeWeil.Money.payRight 7098368 q366 q34 q27 q32 (@HeckeWeil.Money.payRight 7098368 q157 q33 q30 q32 q152)))
   have q376 := HeckeWeil.Money.payLeaf 0 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q377 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q363 _ q376)
   have q378 := HeckeWeil.Money.payRight _ _ _ (q344 + q35) _ (HeckeWeil.Money.payRight _ _ _ q372 _ q377)
   have q379 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002
     (Real.log 1)
   have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 78082048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q379
   have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q380
   have q382 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q343 _ q381)
   have q383 := HeckeWeil.Money.payLeft _ _ _ (q372 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q363 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q382
   have q384 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q390 := fun (q385 : 0 < q53) (q386 : 0 ≤ q52) => have q389 := (fun (q387 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q387 q386) q385 :);
     (HeckeWeil.Money.refuteLe _ _ q389 :)
   have q391 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q52)
   have q400 := fun (q392 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q393 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q395 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q392 :);
     have q396 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q393 :); have q399 := (fun (q394 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q397 := (HeckeWeil.Money.stepTL _ _ _ q396
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q394) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q395 q397) :) :); (HeckeWeil.Money.refuteLe _ _ q399 :)
   have q401 := HeckeWeil.Money.protectCut _ q400 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q403 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q292)
   have q404 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q403
   let q405 := q343 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 348449143727040986586495598010130648529919999999999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663483710404 (Real.log 1))) + q35
   have q406 := HeckeWeil.Money.payRight _ _ _ q405 _ (HeckeWeil.Money.payRight _ _ _ q372 _ q404)
   let q407 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q58 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q408 := HeckeWeil.Money.payLeft _ _ _ q407 _ (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278047027200 q256 _ q50 q36 (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278047027200 _ _ q40 q36
     (@HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278118010880 12077247321579240595087937427031128278047027200 q36)))
   have q412 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q300) _ (HeckeWeil.Money.payLeaf 0 1 q53)
   have q413 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q412
   let q414 := HeckeWeil.Money.scale 0 q53
   have q415 := HeckeWeil.Money.payRight _ _ _ q414 _ (HeckeWeil.Money.payLeaf 1 1 q300)
   have q416 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q415
   have q421 := fun (q409 : q300 = q53) (q410 : q300 ≤ q15) => have q417 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q413 q416 (HeckeWeil.Money.flipEq _ _ q409) :); have q420 := (fun (q411 : q15 < q53) =>
     have q418 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q300 q15 q416 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q410) (@HeckeWeil.Money.payLt 0 _ _ _ q15 q53
     (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q413 q411) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q417 q418) :) :); (HeckeWeil.Money.refuteLt _ _ q420 :)
   have q422 := HeckeWeil.Money.DB.logPosLe _ _ q264 (HeckeWeil.Money.flipEq _ _ q269)
   have q423 := HeckeWeil.Money.protectCut _ q421 (HeckeWeil.Money.DB.rpLog _ _ _ q324 q325) q422
   have q427 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1)
   have q428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 78082048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q427
   have q429 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q428
   have q430 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q343 _ q429)
   let q431 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080 q36 + q40 + q50
   let q432 := q431 + q407
   have q433 := HeckeWeil.Money.payLeaf 78082048 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q434 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)) _ q433
   have q435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q434
   have q436 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q343 _ q435)
   let q437 := q343 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831819937250
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q35
   have q438 := HeckeWeil.Money.payScale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 1
     (q343 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q35 + q432) (q437 + q432) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q432 _ q436)
   have q439 := HeckeWeil.Money.payLeaf 0 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q440 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q439)
   have q441 := HeckeWeil.Money.payRight _ _ _ q437 _ (HeckeWeil.Money.payRight _ _ _ q431 _ q440)
   have q447 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q451 := fun (q442 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q443 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q445 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q442 :); have q446 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q443 :); have q450 := (fun (q444 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q448 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q447 q444 :); have q449 := (HeckeWeil.Money.stepTT _ _ _ q445 (HeckeWeil.Money.stepTL _ _ _ q446 q448) :);
     (HeckeWeil.Money.crash _ q449 :) :); (HeckeWeil.Money.refuteLe _ _ q450 :)
   have q452 := HeckeWeil.Money.protectCut _ q451 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q453 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q384 1) HeckeWeil.Money.DB.onePos q452
   have q454 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q432 _ q430) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q438 q441) q453
   let q455 := q59 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q456 := HeckeWeil.Money.payLeft _ _ _ q455 _ (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082519040 q41 _ q50 q36 (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082519040 q37 _ q40 q36
     (@HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082519040 12077247321579240595087937427031128278082519040 q36)))
   let q457 := q79 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q35
   have q458 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 12077247321579240595087937427031128278082519040 1
   have q459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1))) _
     (HeckeWeil.Money.payLeft _ _ _ q78 _ q458)
   let q460 := q431 + q455
   have q461 := HeckeWeil.Money.payLeft _ _ _ q460 _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q459)
   have q462 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q457 _ q456) q461
   have q463 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831819937250 1545887657162142796171255990659984419594562437120
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q464 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)) _ q463
   have q465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q464
   have q466 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q343 _ q465)
   let q467 := q437 + q460
   have q468 := HeckeWeil.Money.payScale 12077247321579240595087937427031128278082519040 128 q467 (q343 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q35 + q460) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q460 _ q466)
   have q469 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q462 (HeckeWeil.Money.payNeg _ _ _ _ q468)
   let q470 := q51 + q455
   have q471 := HeckeWeil.Money.payScale 35491840 340282366920938463463374607431768211456 (q457 + q470) q467 (q36 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q469
   have q472 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1) _
     (HeckeWeil.Money.payLeaf 234246144 35491840 q15)
   have q473 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) _ q472
   have q474 := HeckeWeil.Money.payLeft _ _ _ q470 _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q473)
   have q479 := fun (q475 : 0 < q38) => have q478 := (fun (q476 : q15 ≤ 0) => have q477 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q15) q476 :); (HeckeWeil.Money.absurdLe _ _ q477 q475 :) :);
     (HeckeWeil.Money.refuteLe _ _ q478 :)
   have q482 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q125
   have q483 := HeckeWeil.Money.payRight _ _ _ q51 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q482)
   let q484 := q64 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q35
   let q485 := q484 + q61
   have q486 := HeckeWeil.Money.payScale 8665 4096 q485 (q484 + q470) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q484 _ q483)
   have q487 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370 164825630 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q488 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)) _ q487
   have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q488
   have q490 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q64 _ q489)
   have q491 := HeckeWeil.Money.payScale 8665 19022 q485 q65 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q61 _ q490)
   have q492 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q498 := fun (q2 : height E P ≤ Param.allowance u none) (q3 : j ≤ 2 * (n * Param.jScale u s none)) => have q496 := (fun (q13 : ¬j * q7 ≤ q11) => have q178 := (HeckeWeil.Money.Translate.no _ _
     (HeckeWeil.Money.Translate.r_le _ _ _ _ q170 q177) q13 :); have q179 := (HeckeWeil.Money.stepLT _ _ _ q165 (HeckeWeil.Money.refuteLe _ _ q178) :); have q180 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q179) :);
     have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q131 _ q155) q163 q180 :); have q215 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ q201 q179 q203)
     (HeckeWeil.Money.Translate.yes _ _ q214 q3) :); have q216 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q215) :); have q217 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q185
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q191 q195) q216 :); have q229 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q228 q215) :); have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q195 q223
     (HeckeWeil.Money.weakenEq _ _ q229) :); have q231 := (HeckeWeil.Money.stepLL _ _ _ q181 (HeckeWeil.Money.stepLL _ _ _ q217 q230) :); have q232 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q84 q112)
     (HeckeWeil.Money.stepLL _ _ _ q151 q231) :); have q251 := (HeckeWeil.Money.protectCut _ q250 (HeckeWeil.Money.protectCut _ q228 q215) q164 :); have q252 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q244 q251) :);
     have q253 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q239 (HeckeWeil.Money.weakenEq _ _ q252) :); have q277 := (HeckeWeil.Money.protectCut _ q276 (HeckeWeil.Money.protectCut _ q228 q215) (HeckeWeil.Money.relax _ _ q251) :);
     have q278 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 38 q270) q277 :); have q279 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q278) :); have q327 := (HeckeWeil.Money.protectCut _ q323
     (HeckeWeil.Money.DB.mulScale 99 0 q15) (HeckeWeil.Money.DB.rpLog _ _ _ q324 q325) (HeckeWeil.Money.protectCut _ q244 q251) q326 :); have q328 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q327) :);
     have q329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q287 q291) q295 q328 :); have q330 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q263 q279) q329 :);
     have q368 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q201 q179 q203) (HeckeWeil.Money.Translate.yes _ _ q214 q3) :); have q369 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 7098368 _ q345 _ _
     (@HeckeWeil.Money.payRight 7098368 _ q285 q344 _ (@HeckeWeil.Money.payRight 7098368 _ q183 q284 _ q161))) q367 q368 :); have q370 := (HeckeWeil.Money.stepTL _ _ _ q347 (HeckeWeil.Money.stepLL _ _ _ q361 q369) :);
     have q371 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q253 q330) q370 :); have q375 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 7098368 _ _ _ q24 (@HeckeWeil.Money.payRight 7098368 _ _ q344 q24
     (@HeckeWeil.Money.payLeft 7098368 q27 q284 q366 q24 (HeckeWeil.Money.payRight _ _ _ q20 _ q261)))) q374 (@HeckeWeil.Money.DB.logPosLt _ q31 q278 (HeckeWeil.Money.refuteLe _ _ q178)) :);
     have q402 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q384 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q390 q327 q391) q401 :); have q424 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right q53) _ _ _ (HeckeWeil.Money.Bridge.right q15) q327 q423 :); have q425 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q406 (HeckeWeil.Money.payRight _ _ _ q405 _ q408) q424 :);
     have q426 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q378 q383 q402) q425 :); have q480 := (HeckeWeil.Money.protectCut _ q479 (HeckeWeil.Money.protectCut _ q244 q251) :);
     have q481 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q15) 128 q480 :); have q493 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q471 q474 q481)
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q486 q491 q492) :); have q494 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q375 q426) (HeckeWeil.Money.stepTL _ _ _ q454 q493) :); have q495 := (HeckeWeil.Money.stepLT _ _ _ q232
     (HeckeWeil.Money.stepTT _ _ _ q371 q494) :); (HeckeWeil.Money.crash _ q495 :) :); (fun (q5 : 650 * allowanceBase E (Param.lvl u none) P ≤ q8) => Eq.mpr q12 (byContradiction q496) :)
   have q500 := fun (q1 : i = none) => @Eq.ndrec (Param.Index u) none (fun i => height E P ≤ Param.allowance u i → j ≤ 2 * (n * Param.jScale u s i) → let b := Option.elim i q7 fun x => Param.X u ^ (151 * Param.B); 650 * allowanceBase E
     (Param.lvl u i) P ≤ b → j * b ≤ n * share u s i) q498 i (Eq.symm q1) hp hle hb
   let q509 : ℝ := Nat.cast (Param.cap u)
   let q510 := n * (s / q509)
   let q511 := j * Param.X u ^ (151 * Param.B)
   have q514 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) HeckeWeil.Money.LogConst.lower
   have q515 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
     (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) HeckeWeil.Money.LogConst.upper
   have q516 := HeckeWeil.Money.payLeaf 69320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q517 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q516
   have q523 := fun (q518 : q53 ≤ 0) (q519 : 0 < q52) => have q522 := (fun (q520 : 0 < Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q520 q519) q518 :);
     (HeckeWeil.Money.refuteLt _ _ q522 :)
   let q525 := q509⁻¹
   let q526 := Real.log q525
   let q527 := Real.log q509
   let q528 := q14 ^ 30200000000
   let q529 := Real.log q528
   let q530 : ℝ := Nat.cast (Param.D u)
   let q531 := q530 ^ 2
   let q532 := Real.log q531
   let q533 := Real.log q530
   let q534 := HeckeWeil.Money.scale 2 q533
   let q535 := q531⁻¹
   let q536 := Real.log q535
   let q537 := q14 ^ 100
   let q538 := Real.log q537
   let q539 := q537 ^ 20000000
   let q540 := Real.log q539
   let q541 := HeckeWeil.Money.scale 20000000 q538
   let q542 := Real.log (q14 ^ 200000)
   let q543 := Real.log (q14 ^ 20000000000)
   let q544 := Real.log (q528 * j)
   let q545 := q529 + Real.log j
   let q546 := q539 * q21
   let q547 := q535 * q546
   let q548 := HeckeWeil.Money.NormLemma.qp 1 0 * q547
   let q549 := Real.log q548
   let q550 := Real.log q547
   let q551 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q550
   let q552 := Real.log q546
   let q553 := q536 + q552
   let q554 := q540 + q22
   let q555 := Real.log (q525 * q21)
   let q556 := q526 + q22
   let q557 := HeckeWeil.Money.scale 2147483648 q53
   have q582 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q527
   let q583 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q526
   let q584 := HeckeWeil.Money.scale 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q53
   have q585 := HeckeWeil.Money.payRight _ _ _ q584 _ (HeckeWeil.Money.payRight _ _ _ q583 _ q582)
   have q586 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q585
   let q587 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q22
   let q588 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q555
   let q589 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q529
   let q590 := q587 + (q588 + q589)
   let q591 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002148920000000000 q15
   let q592 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q544
   let q593 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 (Real.log j)
   let q594 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q532
   let q595 := q593 + q594
   let q596 := q591 + q592 + q595
   let q597 := q590 + q596
   let q598 := HeckeWeil.Money.scale 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074460000000 q538
   let q599 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q536 + q598
   let q600 := HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q533 + q599
   let q601 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q552
   let q602 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q540 + q601
   let q603 := HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q550
   let q604 := q603 + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q549
   let q605 := q602 + q604
   let q606 := q600 + q605
   let q607 := HeckeWeil.Money.scale 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q300
   let q608 := HeckeWeil.Money.scale 1733 q54
   let q609 := HeckeWeil.Money.scale 1733 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q608
   let q610 := q607 + q609
   let q611 := HeckeWeil.Money.scale 1733 q56
   let q612 := HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q543 + HeckeWeil.Money.scale 1733 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q613 := q611 + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q542 + q612
   let q614 := q610 + q613
   let q615 := q606 + q614
   have q616 := HeckeWeil.Money.payLeft _ _ _ q615 _ (HeckeWeil.Money.payLeft _ _ _ q597 _ q586)
   have q617 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q526
   let q618 := HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q527
   have q619 := HeckeWeil.Money.payRight _ _ _ q584 _ (HeckeWeil.Money.payLeft _ _ _ q618 _ q617)
   have q620 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q619
   have q621 := HeckeWeil.Money.payLeft _ _ _ q615 _ (HeckeWeil.Money.payLeft _ _ _ q597 _ q620)
   have q623 := HeckeWeil.Money.payLeft _ _ _ q596 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q587 q529
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q589 q588 q529
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q529)))
   let q624 := HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q526 + q618
   let q625 := q584 + q624
   let q626 := HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q625
   have q627 := HeckeWeil.Money.payLeft _ _ _ q615 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q623)
   let q628 := q587 + (q588 + HeckeWeil.Money.scale 0 q529)
   have q629 := HeckeWeil.Money.payRight _ _ _ q628 _ (@HeckeWeil.Money.payLeft 755000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001622434600000000 _ _ q595 q15
     (@HeckeWeil.Money.payLeft 755000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001622434600000000 q591 _ q592 q15
     (@HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002148920000000000 755000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001622434600000000 q15)))
   have q630 := HeckeWeil.Money.payLeft _ _ _ q615 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q629)
   let q631 := HeckeWeil.Money.scale 1755000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003771354600000000 q15 + q592
   let q632 := q626 + (q628 + (q631 + q595))
   let q633 := q632 + q615
   have q634 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 30200000000 (q626 + (q628 + q596) + q615) q633 q15 q630
   have q636 := HeckeWeil.Money.payLeft _ _ _ q614 _ (@HeckeWeil.Money.payLeft 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 _ q600 q605 q533
     (@HeckeWeil.Money.payLeft 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 _ _ q599 q533
     (@HeckeWeil.Money.payLeaf 0 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q533)))
   let q637 := HeckeWeil.Money.scale 0 q533
   let q638 := q637 + q599
   let q639 := q638 + q605 + q614
   have q640 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 2 (q632 + q639) q633 q533 (HeckeWeil.Money.payRight _ _ _ q632 _ q636)
   have q641 := HeckeWeil.Money.payRight _ _ _ q628 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q595 _ q631 q532
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q594 _ q593 q532
     (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q532)))
   have q642 := HeckeWeil.Money.payLeft _ _ _ q639 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q641)
   have q645 := HeckeWeil.Money.payLeft _ _ _ q605 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q599 q637 q536
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q598 q536
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q536)))
   have q646 := HeckeWeil.Money.payRight _ _ _ (q626 + (q628 + (q631 + (q593 + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q532)))) _
     (HeckeWeil.Money.payLeft _ _ _ q614 _ q645)
   have q648 := HeckeWeil.Money.payLeaf 0 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074460000000 q538
   let q649 := HeckeWeil.Money.scale 0 q536
   have q650 := HeckeWeil.Money.payRight _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q649 _ q648)
   have q651 := HeckeWeil.Money.payLeft _ _ _ q614 _ (HeckeWeil.Money.payLeft _ _ _ q605 _ q650)
   have q652 := HeckeWeil.Money.payRight _ _ _ q628 _ (@HeckeWeil.Money.payLeft 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446000000000 q631 _ q595 q15
     (@HeckeWeil.Money.payLeft 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446000000000 _ _ q592 q15
     (@HeckeWeil.Money.payLeaf 1755000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003771354600000000 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446000000000 q15)))
   let q653 := HeckeWeil.Money.scale 0 q538
   let q654 := q637 + (q649 + q653)
   let q655 := q654 + q605 + q614
   have q656 := HeckeWeil.Money.payLeft _ _ _ q655 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q652)
   let q657 := q626 + (q628 + (HeckeWeil.Money.scale 1805000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003878800600000000 q15 + q592 + q595))
   have q658 := HeckeWeil.Money.payScale 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074460000000 100 (q632 + q655) (q657 + q655) q15 q656
   have q660 := HeckeWeil.Money.payRight _ _ _ q654 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q602 q604 q540
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q601 q540
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q540)))
   have q661 := HeckeWeil.Money.payRight _ _ _ q657 _ (HeckeWeil.Money.payLeft _ _ _ q614 _ q660)
   let q662 := HeckeWeil.Money.scale 0 q540
   let q663 := q662 + q601
   let q664 := q663 + q604
   let q665 := q637 + (q649 + q598)
   let q666 := q665 + q664
   have q667 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 20000000 (q657 + (q654 + q664 + q614)) (q657 + (q666 + q614)) q538
     (@HeckeWeil.Money.payRight 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074460000000 _ _ q657 q538
     (@HeckeWeil.Money.payLeft 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074460000000 _ _ q614 q538
     (@HeckeWeil.Money.payLeft 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074460000000 q654 _ _ q538 q650)))
   have q670 := HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q542
   have q671 := HeckeWeil.Money.payLeft _ _ _ q612 _ (HeckeWeil.Money.payRight _ _ _ q611 _ q670)
   have q672 := HeckeWeil.Money.payRight _ _ _ q666 _ (HeckeWeil.Money.payRight _ _ _ q610 _ q671)
   have q673 := HeckeWeil.Money.payRight _ _ _ q628 _ (@HeckeWeil.Money.payLeft 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010744600000 _ _ q595 q15
     (@HeckeWeil.Money.payLeft 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010744600000 _ _ q592 q15
     (@HeckeWeil.Money.payLeaf 1805000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003878800600000000 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010744600000 q15)))
   let q674 := HeckeWeil.Money.scale 0 q542
   let q675 := q611 + q674
   let q676 := q675 + q612
   let q677 := q666 + (q610 + q676)
   have q678 := HeckeWeil.Money.payLeft _ _ _ q677 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q673)
   let q679 := q626 + (q628 + (HeckeWeil.Money.scale 1805005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003878811344600000 q15 + q592 + q595)) + q677
   have q680 := HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 200000 (q657 + q677) q679 q15 q678
   have q682 := HeckeWeil.Money.payRight _ _ _ q628 _ (@HeckeWeil.Money.payLeft 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002148920000000000 _ _ q595 q15
     (@HeckeWeil.Money.payLeft 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002148920000000000 _ _ q592 q15
     (@HeckeWeil.Money.payLeaf 805005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001729891344600000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002148920000000000 q15)))
   have q683 := HeckeWeil.Money.payLeft _ _ _ q677 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q682)
   let q684 := HeckeWeil.Money.scale 805005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001729891344600000 q15
   let q685 := q628 + (q684 + q592 + q595)
   let q686 := q626 + q685
   have q687 := HeckeWeil.Money.payScale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 20000000000 (q686 + q677) q679 q15 q683
   have q688 := HeckeWeil.Money.payRight _ _ _ q610 _ (@HeckeWeil.Money.payRight 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q612 _ q675 q543
     (@HeckeWeil.Money.payLeft 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 _ _ _ q543
     (@HeckeWeil.Money.payLeaf 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q543)))
   have q689 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payRight _ _ _ q666 _ q688)
   have q691 := HeckeWeil.Money.payLeaf 0 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q692 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q691
   have q693 := HeckeWeil.Money.payLeft _ _ _ q685 _ (HeckeWeil.Money.payLeft _ _ _ q625 _ q692)
   let q694 := HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214892 q543
   let q695 := q694 + HeckeWeil.Money.scale 1733 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q696 := q675 + q695
   let q697 := q666 + (q610 + q696)
   let q698 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q625 + q685
   let q699 := q698 + q697
   have q700 := HeckeWeil.Money.payScale 1733 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q699 (q686 + q697) 1 (HeckeWeil.Money.payLeft _ _ _ q697 _ q693)
   have q701 := HeckeWeil.Money.payLeaf 1733 1733 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q702 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q701
   have q703 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q702
   have q704 := HeckeWeil.Money.payLeft _ _ _ q685 _ (HeckeWeil.Money.payLeft _ _ _ q625 _ q703)
   have q705 := HeckeWeil.Money.payScale 1733 1 q699 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 3466
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q625 + q685 + q697) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (HeckeWeil.Money.payLeft _ _ _ q697 _ q704)
   have q708 := HeckeWeil.Money.payLeaf 1733 1733 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q709 := HeckeWeil.Money.payRight _ _ _ q675 _ (HeckeWeil.Money.payRight _ _ _ q694 _ q708)
   have q710 := HeckeWeil.Money.payRight _ _ _ q666 _ (HeckeWeil.Money.payRight _ _ _ q610 _ q709)
   have q712 := HeckeWeil.Money.payLeaf 0 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q53
   have q713 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q712)
   let q714 := q694 + HeckeWeil.Money.scale 3466 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q715 := q675 + q714
   have q716 := HeckeWeil.Money.payLeft _ _ _ (q666 + (q610 + q715)) _ (HeckeWeil.Money.payLeft _ _ _ q685 _ q713)
   have q717 := HeckeWeil.Money.payRight _ _ _ q666 _ (@HeckeWeil.Money.payLeft 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q610 _ q715 q300
     (@HeckeWeil.Money.payLeft 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q607 _ q609 q300
     (@HeckeWeil.Money.payLeaf 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q300)))
   let q718 := q414 + q624
   let q719 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q718
   have q720 := HeckeWeil.Money.payRight _ _ _ (q719 + q685) _ q717
   have q722 := HeckeWeil.Money.payRight _ _ _ q628 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q595 q544
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q592 q684 q544
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q544)))
   let q723 := HeckeWeil.Money.scale 389990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000838057310800000 q300
   let q724 := q723 + q609
   let q725 := q724 + q715
   let q726 := q666 + q725
   have q727 := HeckeWeil.Money.payLeft _ _ _ q726 _ (HeckeWeil.Money.payRight _ _ _ q719 _ q722)
   let q728 := HeckeWeil.Money.scale 0 q544
   let q729 := q684 + q728
   have q730 := HeckeWeil.Money.payLeft _ _ _ (q729 + q595) _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q587 q529
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q589 q588 q529
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q529)))
   have q731 := HeckeWeil.Money.payLeft _ _ _ q726 _ (HeckeWeil.Money.payRight _ _ _ q719 _ q730)
   have q732 := HeckeWeil.Money.payRight _ _ _ q590 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q595 _ q729 _
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q593 _ q594 _
     (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _)))
   have q733 := HeckeWeil.Money.payLeft _ _ _ q726 _ (HeckeWeil.Money.payRight _ _ _ q719 _ q732)
   have q735 := HeckeWeil.Money.payRight _ _ _ q665 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q604 q663 q549
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q603 q549
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q549)))
   let q736 := HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 (Real.log j) + q594
   let q737 := q729 + q736
   let q738 := q590 + q737
   have q739 := HeckeWeil.Money.payRight _ _ _ (q719 + q738) _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q735)
   have q740 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q741 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q740
   have q742 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q741
   have q743 := HeckeWeil.Money.payLeft _ _ _ q738 _ (HeckeWeil.Money.payLeft _ _ _ q718 _ q742)
   let q744 := HeckeWeil.Money.scale 0 q549
   let q745 := q603 + q744
   let q746 := q663 + q745
   have q747 := HeckeWeil.Money.payLeft _ _ _ (q665 + q746 + q725) _ q743
   have q748 := HeckeWeil.Money.payRight _ _ _ q665 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q745 _ q663 q550
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q603 _ q744 q550
     (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q550)))
   let q749 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q718
   let q750 := q749 + q738
   have q751 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q748)
   have q755 := HeckeWeil.Money.payLeft _ _ _ q746 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q599 q637 q536
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q649 _ q598 q536
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q536)))
   have q756 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q755)
   have q757 := HeckeWeil.Money.payRight _ _ _ q638 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q663 _ q745 q552
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q601 _ q662 q552
     (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q552)))
   have q758 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q757)
   have q760 := HeckeWeil.Money.payLeft _ _ _ q745 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q662 _ q601 q540
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q540))
   have q761 := HeckeWeil.Money.payLeft _ _ _ q725 _ (HeckeWeil.Money.payRight _ _ _ q638 _ q760)
   have q762 := HeckeWeil.Money.payRight _ _ _ q749 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q590 _ q737 q22
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q587 _ _ q22
     (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q22)))
   let q763 := q602 + q745
   let q764 := q638 + q763
   let q765 := q764 + q725
   have q766 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q750 _ q761) (HeckeWeil.Money.payLeft _ _ _ q765 _ q762)
   have q768 := HeckeWeil.Money.payLeft _ _ _ q765 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q749 q738 q526
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q718 _ q526
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q624 q414 q526 (HeckeWeil.Money.payLeft _ _ _ q618 _ q617))))
   have q769 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q768 (HeckeWeil.Money.payLeft _ _ _ q765 _ q762)
   have q770 := HeckeWeil.Money.payLeft _ _ _ q737 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q587 q555
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q588 _ q589 q555
     (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q555)))
   let q771 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q414 + (q583 + q618))
   have q772 := HeckeWeil.Money.payLeft _ _ _ q765 _ (HeckeWeil.Money.payRight _ _ _ q771 _ q770)
   let q775 := q281 + q674
   let q776 := q775 + q714
   have q777 := HeckeWeil.Money.payLeft _ _ _ q776 _ (@HeckeWeil.Money.payRight 1733 _ q609 q723 _ (@HeckeWeil.Money.payLeft 1733 _ _ q608 _ (@HeckeWeil.Money.payLeaf 0 1733 _)))
   let q778 := q587 + (HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q555 + q589)
   let q779 := q771 + (q778 + q737)
   have q780 := HeckeWeil.Money.payRight _ _ _ q779 _ (HeckeWeil.Money.payRight _ _ _ q764 _ q777)
   have q781 := HeckeWeil.Money.payLeft _ _ _ q674 _ (HeckeWeil.Money.payLeaf 0 1733 q56)
   have q782 := HeckeWeil.Money.payRight _ _ _ q724 _ (HeckeWeil.Money.payLeft _ _ _ q714 _ q781)
   have q783 := HeckeWeil.Money.payRight _ _ _ q779 _ (HeckeWeil.Money.payRight _ _ _ q764 _ q782)
   have q784 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 1733 1733 q54)
   have q785 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payRight _ _ _ q723 _ q784)
   have q786 := HeckeWeil.Money.payRight _ _ _ q779 _ (HeckeWeil.Money.payRight _ _ _ q764 _ q785)
   have q788 := HeckeWeil.Money.payRight _ _ _ q775 _ (HeckeWeil.Money.payRight _ _ _ q694 _ q708)
   let q789 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 3466 q54
   let q790 := q723 + q789
   have q791 := HeckeWeil.Money.payRight _ _ _ q764 _ (HeckeWeil.Money.payRight _ _ _ q790 _ q788)
   have q792 := HeckeWeil.Money.payRight _ _ _ q779 _ (@HeckeWeil.Money.payRight 1733 _ _ q764 q56 (@HeckeWeil.Money.payRight 1733 _ q696 q790 q56 (@HeckeWeil.Money.payLeft 1733 q775 q675 q695 q56 q781)))
   have q794 := HeckeWeil.Money.payRight _ _ _ q764 _ (@HeckeWeil.Money.payLeft 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 _ q790 q696 q300
     (@HeckeWeil.Money.payLeft 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q607 q723 q789 q300
     (@HeckeWeil.Money.payLeaf 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q300)))
   have q795 := HeckeWeil.Money.payRight _ _ _ q778 _ (@HeckeWeil.Money.payLeft 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q729 _ q736 q15
     (@HeckeWeil.Money.payLeft 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q684 q591 q728 q15
     (@HeckeWeil.Money.payLeaf 805005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001729891344600000 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q15)))
   let q796 := q607 + q789
   have q797 := HeckeWeil.Money.payLeft _ _ _ (q764 + (q796 + q696)) _ (HeckeWeil.Money.payRight _ _ _ q771 _ q795)
   have q800 := HeckeWeil.Money.payLeaf 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q543
   have q801 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q800
   have q802 := HeckeWeil.Money.payRight _ _ _ q796 _ (HeckeWeil.Money.payRight _ _ _ q675 _ q801)
   let q803 := q591 + q728
   let q804 := q778 + (q803 + q736)
   let q805 := q771 + q804
   have q806 := HeckeWeil.Money.payRight _ _ _ q805 _ (HeckeWeil.Money.payRight _ _ _ q764 _ q802)
   have q807 := HeckeWeil.Money.payLeft _ _ _ q763 _ (@HeckeWeil.Money.payLeft 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q637 _ q599 q533
     (@HeckeWeil.Money.payLeaf 0 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446 q533))
   let q808 := q796 + q676
   have q809 := HeckeWeil.Money.payRight _ _ _ q805 _ (HeckeWeil.Money.payLeft _ _ _ q808 _ q807)
   let q810 := q600 + q763
   have q811 := HeckeWeil.Money.payLeft _ _ _ (q810 + q808) _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ q771 q804 q527
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ _ q527
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q414 q527 (HeckeWeil.Money.payRight _ _ _ q583 _ q582))))
   have q813 := HeckeWeil.Money.payRight _ _ _ q803 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q593 _ q594 _
     (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _))
   let q814 := q583 + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q527
   let q815 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q414 + q814)
   have q816 := HeckeWeil.Money.payRight _ _ _ q815 _ (HeckeWeil.Money.payRight _ _ _ q778 _ q813)
   let q817 := q796 + q613
   have q818 := HeckeWeil.Money.payLeft _ _ _ (q810 + q817) _ q816
   have q819 := HeckeWeil.Money.payRight _ _ _ q602 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q744 _ q603 q549
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q549))
   have q820 := HeckeWeil.Money.payLeft _ _ _ q817 _ (HeckeWeil.Money.payRight _ _ _ q600 _ q819)
   let q821 := q803 + q595
   have q822 := HeckeWeil.Money.payRight _ _ _ (q815 + (q778 + q821)) _ q820
   have q825 := HeckeWeil.Money.payLeft _ _ _ q821 _ (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q587 q555
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q588 _ q589 q555
     (@HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q555)))
   let q826 := q606 + q817
   have q827 := HeckeWeil.Money.payLeft _ _ _ q826 _ (HeckeWeil.Money.payRight _ _ _ q815 _ q825)
   have q828 := HeckeWeil.Money.payRight _ _ _ q590 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q803 _ q595 q544
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q728 q592 q591 q544
     (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q544)))
   have q829 := HeckeWeil.Money.payLeft _ _ _ q826 _ (HeckeWeil.Money.payRight _ _ _ q815 _ q828)
   have q830 := HeckeWeil.Money.payLeft _ _ _ q826 _ (@HeckeWeil.Money.payLeft 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q815 _ q597 q53
     (@HeckeWeil.Money.payRight 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 _ _ _ q53
     (@HeckeWeil.Money.payLeft 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 q414 q584 q814 q53 q712)))
   have q833 := HeckeWeil.Money.payLeaf 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 53723 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q834 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q833
   have q835 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q834
   let q836 := q584 + q814
   have q837 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q836 _ q835)
   let q838 := q606 + (q607 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q608) + q613)
   let q839 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q836 + q597
   let q840 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000107446
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q836 + q597
   have q841 := HeckeWeil.Money.payScale 1733 31 (q839 + q838) (q840 + q838) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q838 _ q837)
   have q842 := HeckeWeil.Money.payRight _ _ _ q840 _ (@HeckeWeil.Money.payRight 1733 _ q817 q606 q54 (@HeckeWeil.Money.payLeft 1733 _ q796 q613 q54 (@HeckeWeil.Money.payRight 1733 _ q789 q607 q54 q784)))
   have q843 := HeckeWeil.Money.payLeft _ _ _ q613 _ (@HeckeWeil.Money.payRight 1733 _ q609 q607 _ (@HeckeWeil.Money.payLeft 1733 _ _ q608 _ (@HeckeWeil.Money.payLeaf 0 1733 _)))
   have q844 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payRight _ _ _ q606 _ q843)
   have q848 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q849 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q848
   have q850 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q849
   have q851 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q836 _ q850)
   let q852 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q836 + q597 + q615
   have q853 := HeckeWeil.Money.payScale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q852 (q839 + q615) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q615 _ q851)
   have q854 := HeckeWeil.Money.payScale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q852
     (HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1733
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q836 + q597 + q615) 1 (@HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q615 _
     (@HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q597 _
     (@HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q836 _ q692)))
   have q860 := fun (q524 : q526 = -q527 → q529 = HeckeWeil.Money.scale 30200000000 q15 → q532 = q534 → q536 = -q532 → q538 = q298 → q540 = q541 → q542 = HeckeWeil.Money.scale 200000 q15 → q543 = HeckeWeil.Money.scale 20000000000 q15 → q300 = q53 → q544 = q545 → q549 = q551 → q550 = q553 → q552 = q554 → q555 = q556 → q300 ≤ q15 → q543 ≤ q533 → q527 ≤ q542 → Real.log j ≤ q549 → q555 < q544 → 0 < q53 → q557 ≤ Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (q558 : q555 < q544) (q559 : q555 = q556) (q560 : q552 = q554) (q561 : q550 = q553) (q562 : q549 = q551) (q563 : Real.log j ≤ q549) (q564 : q527 ≤ q542) (q565 : q544 = q545) (q566 : q543 ≤ q533)
     (q567 : q300 ≤ q15) (q568 : q300 = q53) (q569 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q56)
     (q570 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q571 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q572 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q573 : q543 = HeckeWeil.Money.scale 20000000000 q15) (q574 : q542 = HeckeWeil.Money.scale 200000 q15) (q575 : q540 = q541) (q576 : q538 = q298) (q577 : q536 = -q532) (q578 : q532 = q534)
     (q579 : q529 = HeckeWeil.Money.scale 30200000000 q15) (q580 : q526 = -q527) => have q622 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q616) q621 (HeckeWeil.Money.flipEq _ _ q580) :);
     have q635 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q627 q634 (HeckeWeil.Money.weakenEq _ _ q579) :); have q643 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q640 q642 (HeckeWeil.Money.flipEq _ _ q578) :);
     have q644 := (HeckeWeil.Money.stepLL _ _ _ q622 (HeckeWeil.Money.stepLL _ _ _ q635 q643) :); have q647 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q646
     (@HeckeWeil.Money.payNeg 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ q532
     (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q632 _ _ q532 (HeckeWeil.Money.payRight _ _ _ q626 _ q641))) (HeckeWeil.Money.weakenEq _ _ q577) :);
     have q659 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q632 _ q651) q658 (HeckeWeil.Money.weakenEq _ _ q576) :); have q668 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q661 q667 (HeckeWeil.Money.weakenEq _ _ q575) :);
     have q669 := (HeckeWeil.Money.stepLL _ _ _ q647 (HeckeWeil.Money.stepLL _ _ _ q659 q668) :); have q681 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q657 _ q672) q680 (HeckeWeil.Money.weakenEq _ _ q574) :);
     have q690 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q687 q689 (HeckeWeil.Money.flipEq _ _ q573) :); have q706 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q700 q705 (@HeckeWeil.Money.flipEq _ _ q572) :);
     have q707 := (HeckeWeil.Money.stepLL _ _ _ q681 (HeckeWeil.Money.stepLL _ _ _ q690 q706) :); have q711 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q697 _ q704) (HeckeWeil.Money.payRight _ _ _ q698 _ q710)
     (@HeckeWeil.Money.flipEq _ _ q571) :); have q721 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q716 q720 (HeckeWeil.Money.flipEq _ _ q568) :); have q734 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q727 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q731 q733)
     (HeckeWeil.Money.weakenEq _ _ q565) :); have q752 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q739 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q747 q751) (HeckeWeil.Money.weakenEq _ _ q562) :); have q753 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q711 q721) (HeckeWeil.Money.stepLL _ _ _ q734 q752) :); have q754 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q644 q669) (HeckeWeil.Money.stepLL _ _ _ q707 q753) :);
     have q759 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q751 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q756 q758) (HeckeWeil.Money.weakenEq _ _ q561) :); have q767 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q758 q766
     (HeckeWeil.Money.weakenEq _ _ q560) :); have q773 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q769 q772 (HeckeWeil.Money.flipEq _ _ q559) :); have q774 := (HeckeWeil.Money.stepLL _ _ _ q759 (HeckeWeil.Money.stepLL _ _ _ q767 q773) :);
     have q793 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q779 _ q791) q792 q569 :); have q798 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q779 _ q794) q797 q567 :);
     have q812 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q811 (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 _ _ _ q542
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q808 _ q810 q542
     (@HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053723 q676 q613 q796 q542 q671))) q564 :); have q823 := (HeckeWeil.Money.stepLL _ _ _ q812
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q818 q822 q563) :); have q824 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q806 q809 q566) q823 :); have q859 := (fun (q581 : 0 < q53) =>
     have q787 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q780 q783) q786 (@HeckeWeil.Money.flipEq q54 _ (@HeckeWeil.Money.DB.mulLogP _ q52 q581)) :); have q799 := (HeckeWeil.Money.stepLL _ _ _ q787
     (HeckeWeil.Money.stepLL _ _ _ q793 q798) :); have q831 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 194995000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419028655400000 _) q830 q581 :); have q832 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q827 q829 q558) q831 :); have q845 := (q524 q580 q579 q578 q577 q576 q575 q574 q573 q568 q565 q562 q561 q560 q559 q567 q566 q564 q563 q558 q581 :); have q846 := (HeckeWeil.Money.Bridge.cmpLe _ q557 _
     (@HeckeWeil.Money.Bridge.dyadic _ q53 q54 (HeckeWeil.Money.Bridge.right q53) 31) _ _ _ q384 q581 q845 :); have q847 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q841 q842) q844 q846 :);
     have q855 := (HeckeWeil.Money.stepLT _ _ _ q847 (HeckeWeil.Money.payLt _ _ _ _ _ _ q853 q854 q570) :); have q856 := (HeckeWeil.Money.stepLT _ _ _ q824 (HeckeWeil.Money.stepTT _ _ _ q832 q855) :);
     have q857 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q774 q799) q856 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q754 q857) :) :); (HeckeWeil.Money.refuteLt _ _ q859 :)
   let q882 := HeckeWeil.Money.scale 1 q22
   have q883 := HeckeWeil.Money.payLeft _ _ _ q882 _ (HeckeWeil.Money.payLeaf 1 1 q527)
   let q884 := HeckeWeil.Money.scale 1 q526
   let q885 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7799800000 q53
   have q886 := HeckeWeil.Money.payRight _ _ _ q885 _ (HeckeWeil.Money.payRight _ _ _ q884 _ q883)
   let q887 := HeckeWeil.Money.scale 1 q555
   let q888 := HeckeWeil.Money.scale 1 q529
   let q889 := q887 + q888
   let q890 := HeckeWeil.Money.scale 40000000000 q15
   let q891 := HeckeWeil.Money.scale 1 q544 + HeckeWeil.Money.scale 1 (Real.log j)
   let q892 := q890 + q891
   let q893 := q889 + q892
   let q894 := HeckeWeil.Money.scale 1 q532
   let q895 := HeckeWeil.Money.scale 1 q536
   let q896 := HeckeWeil.Money.scale 1 q540
   let q897 := q541 + q896
   let q898 := q895 + q897
   let q899 := q894 + q534 + q898
   let q900 := HeckeWeil.Money.scale 1 q552
   let q901 := HeckeWeil.Money.scale 1 q550
   let q902 := q900 + (q901 + HeckeWeil.Money.scale 1 q549)
   let q903 := HeckeWeil.Money.scale 7799800000 q300
   let q904 := HeckeWeil.Money.scale 2 q543
   let q905 := q903 + (HeckeWeil.Money.scale 1 q542 + q904)
   let q906 := q902 + q905
   let q907 := q899 + q906
   have q908 := HeckeWeil.Money.payLeft _ _ _ q907 _ (HeckeWeil.Money.payLeft _ _ _ q893 _ q886)
   let q909 := HeckeWeil.Money.scale 2 q527 + q882
   have q910 := HeckeWeil.Money.payLeft _ _ _ q909 _ (HeckeWeil.Money.payLeaf 1 1 q526)
   have q911 := HeckeWeil.Money.payLeft _ _ _ q893 _ (HeckeWeil.Money.payRight _ _ _ q885 _ q910)
   let q913 := HeckeWeil.Money.scale 2 q526 + q909
   let q914 := q885 + q913
   have q915 := HeckeWeil.Money.payRight _ _ _ q914 _ (@HeckeWeil.Money.payLeft 1 _ q889 q892 q529 (@HeckeWeil.Money.payRight 1 _ q888 q887 q529 (@HeckeWeil.Money.payLeaf 0 1 q529)))
   have q916 := HeckeWeil.Money.payLeaf 40000000000 30200000000 q15
   let q917 := q887 + HeckeWeil.Money.scale 0 q529
   have q918 := HeckeWeil.Money.payRight _ _ _ q917 _ (HeckeWeil.Money.payLeft _ _ _ q891 _ q916)
   have q919 := HeckeWeil.Money.payLeft _ _ _ q907 _ (HeckeWeil.Money.payRight _ _ _ q914 _ q918)
   let q920 := q914 + (q917 + (HeckeWeil.Money.scale 70200000000 q15 + q891))
   let q921 := q920 + q907
   have q922 := HeckeWeil.Money.payScale 1 30200000000 (q914 + (q917 + q892) + q907) q921 q15 q919
   have q924 := HeckeWeil.Money.payRight _ _ _ q894 _ (HeckeWeil.Money.payLeaf 0 2 q533)
   have q925 := HeckeWeil.Money.payLeft _ _ _ q906 _ (HeckeWeil.Money.payLeft _ _ _ q898 _ q924)
   let q926 := q894 + q637
   let q927 := q926 + q898
   have q928 := HeckeWeil.Money.payScale 1 2 (q920 + (q927 + q906)) q921 q533 (HeckeWeil.Money.payRight _ _ _ q920 _ q925)
   have q929 := HeckeWeil.Money.payLeft _ _ _ q906 _ (@HeckeWeil.Money.payLeft 1 q926 _ q898 q532 (@HeckeWeil.Money.payLeft 1 q894 _ q637 q532 (@HeckeWeil.Money.payLeaf 1 1 q532)))
   have q931 := HeckeWeil.Money.payLeft _ _ _ q897 _ (HeckeWeil.Money.payLeaf 0 1 q536)
   have q932 := HeckeWeil.Money.payRight 1 (q649 + q897) q898 (HeckeWeil.Money.scale 2 q532 + q637) q536 q931
   have q933 := HeckeWeil.Money.payRight _ _ _ q920 _ (HeckeWeil.Money.payLeft _ _ _ q906 _ q932)
   have q934 := HeckeWeil.Money.payLeft _ _ _ q637 _ (HeckeWeil.Money.payLeaf 1 1 q532)
   have q935 := HeckeWeil.Money.payLeft _ _ _ (q649 + q897) _ q934
   have q936 := HeckeWeil.Money.payRight _ _ _ q920 _ (HeckeWeil.Money.payLeft _ _ _ q906 _ q935)
   have q938 := HeckeWeil.Money.payRight _ _ _ q926 _ (@HeckeWeil.Money.payRight 20000000 _ q897 q649 q538 (@HeckeWeil.Money.payLeft 20000000 q653 q541 q896 q538 (@HeckeWeil.Money.payLeaf 0 20000000 q538)))
   have q939 := HeckeWeil.Money.payRight _ _ _ q920 _ (HeckeWeil.Money.payLeft _ _ _ q906 _ q938)
   have q940 := HeckeWeil.Money.payRight _ _ _ q914 _ (@HeckeWeil.Money.payRight 2000000000 _ _ q917 q15 (@HeckeWeil.Money.payLeft 2000000000 _ _ q891 q15 (@HeckeWeil.Money.payLeaf 70200000000 2000000000 q15)))
   let q941 := q926 + (q649 + (q653 + q896)) + q906
   let q942 := q914 + (q917 + (HeckeWeil.Money.scale 72200000000 q15 + q891))
   have q943 := HeckeWeil.Money.payScale 20000000 100 (q920 + q941) (q942 + q941) q15 (HeckeWeil.Money.payLeft _ _ _ q941 _ q940)
   have q947 := HeckeWeil.Money.payRight _ _ _ q926 _ (@HeckeWeil.Money.payRight 1 _ _ q649 q540 (@HeckeWeil.Money.payRight 1 q662 q896 q653 q540 (@HeckeWeil.Money.payLeaf 0 1 q540)))
   have q948 := HeckeWeil.Money.payRight _ _ _ q942 _ (HeckeWeil.Money.payLeft _ _ _ q906 _ q947)
   have q949 := HeckeWeil.Money.payRight _ _ _ q926 _ (@HeckeWeil.Money.payRight 20000000 _ _ q649 q538 (@HeckeWeil.Money.payLeft 20000000 q653 q541 q662 q538 (@HeckeWeil.Money.payLeaf 0 20000000 q538)))
   have q950 := HeckeWeil.Money.payRight _ _ _ q942 _ (HeckeWeil.Money.payLeft _ _ _ q906 _ q949)
   let q951 := q541 + q662
   let q952 := q926 + (q649 + q951)
   have q953 := HeckeWeil.Money.payScale 1 20000000 (q942 + (q926 + (q649 + (q653 + q662)) + q906)) (q942 + (q952 + q906)) q538 q950
   have q955 := HeckeWeil.Money.payLeft _ _ _ q904 _ (HeckeWeil.Money.payLeaf 0 1 q542)
   have q956 := HeckeWeil.Money.payRight 1 (q674 + q904) (HeckeWeil.Money.scale 1 q542 + q904) q903 q542 q955
   have q957 := HeckeWeil.Money.payRight _ _ _ q952 _ (HeckeWeil.Money.payRight _ _ _ q902 _ q956)
   have q958 := HeckeWeil.Money.payRight _ _ _ q914 _ (@HeckeWeil.Money.payRight 200000 _ _ q917 q15 (@HeckeWeil.Money.payLeft 200000 _ _ q891 q15 (@HeckeWeil.Money.payLeaf 72200000000 200000 q15)))
   let q959 := q903 + (q674 + q904)
   let q960 := q952 + (q902 + q959)
   let q961 := q914 + (q917 + (HeckeWeil.Money.scale 72200200000 q15 + q891)) + q960
   have q962 := HeckeWeil.Money.payScale 1 200000 (q942 + q960) q961 q15 (HeckeWeil.Money.payLeft _ _ _ q960 _ q958)
   have q964 := HeckeWeil.Money.payRight _ _ _ q914 _ (@HeckeWeil.Money.payRight 40000000000 _ _ q917 q15 (@HeckeWeil.Money.payLeft 40000000000 _ _ q891 q15 (@HeckeWeil.Money.payLeaf 32200200000 40000000000 q15)))
   let q965 := HeckeWeil.Money.scale 32200200000 q15
   let q966 := q917 + (q965 + q891)
   let q967 := q914 + q966
   have q968 := HeckeWeil.Money.payScale 2 20000000000 (q967 + q960) q961 q15 (HeckeWeil.Money.payLeft _ _ _ q960 _ q964)
   have q969 := HeckeWeil.Money.payRight _ _ _ q902 _ (@HeckeWeil.Money.payRight 2 _ _ q903 q543 (@HeckeWeil.Money.payRight 2 q904 _ q674 q543 (@HeckeWeil.Money.payLeaf 2 2 q543)))
   have q970 := HeckeWeil.Money.payRight _ _ _ q967 _ (HeckeWeil.Money.payRight _ _ _ q952 _ q969)
   have q972 := HeckeWeil.Money.payLeft _ _ _ q966 _ (@HeckeWeil.Money.payLeft 7799800000 _ q885 q913 q53 (@HeckeWeil.Money.payRight 7799800000 q414 _ _ q53 (@HeckeWeil.Money.payLeaf 0 7799800000 q53)))
   let q973 := q674 + HeckeWeil.Money.scale 4 q543
   let q974 := q903 + q973
   have q975 := HeckeWeil.Money.payLeft _ _ _ (q952 + (q902 + q974)) _ q972
   have q976 := HeckeWeil.Money.payRight _ _ _ q952 _ (@HeckeWeil.Money.payRight 7799800000 q974 _ q902 q300 (@HeckeWeil.Money.payLeft 7799800000 q903 _ q973 q300 (@HeckeWeil.Money.payLeaf 7799800000 7799800000 q300)))
   let q977 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q414 + q913
   have q978 := HeckeWeil.Money.payRight _ _ _ (q977 + q966) _ q976
   have q980 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log j)) _ (HeckeWeil.Money.payLeaf 0 1 q544)
   have q981 := HeckeWeil.Money.payRight _ _ _ q917 _ (HeckeWeil.Money.payRight _ _ _ q965 _ q980)
   let q982 := HeckeWeil.Money.scale 15599600000 q300 + q973
   let q983 := q952 + (q902 + q982)
   have q984 := HeckeWeil.Money.payLeft _ _ _ q983 _ (HeckeWeil.Money.payRight _ _ _ q977 _ q981)
   let q985 := q728 + HeckeWeil.Money.scale 1 (Real.log j)
   have q986 := HeckeWeil.Money.payLeft _ _ _ (q965 + q985) _ (@HeckeWeil.Money.payRight 1 _ q888 q887 q529 (@HeckeWeil.Money.payLeaf 0 1 q529))
   have q987 := HeckeWeil.Money.payLeft _ _ _ q983 _ (HeckeWeil.Money.payRight _ _ _ q977 _ q986)
   have q988 := HeckeWeil.Money.payRight _ _ _ q728 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log j))
   have q989 := HeckeWeil.Money.payRight _ _ _ q889 _ (HeckeWeil.Money.payRight _ _ _ q965 _ q988)
   have q990 := HeckeWeil.Money.payLeft _ _ _ q983 _ (HeckeWeil.Money.payRight _ _ _ q977 _ q989)
   have q994 := HeckeWeil.Money.payLeft _ _ _ q982 _ (@HeckeWeil.Money.payRight 1 _ _ q900 q549 (@HeckeWeil.Money.payRight 1 q744 _ q901 q549 (@HeckeWeil.Money.payLeaf 0 1 q549)))
   let q995 := q728 + HeckeWeil.Money.scale 2 (Real.log j)
   let q996 := q965 + q995
   let q997 := q889 + q996
   have q998 := HeckeWeil.Money.payRight _ _ _ (q977 + q997) _ (HeckeWeil.Money.payRight _ _ _ q952 _ q994)
   have q999 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1000 := HeckeWeil.Money.payLeft _ _ _ q913 _ (HeckeWeil.Money.payLeft _ _ _ q414 _ q999)
   let q1001 := q900 + (q901 + q744)
   let q1002 := q1001 + q982
   have q1003 := HeckeWeil.Money.payLeft _ _ _ (q952 + q1002) _ (HeckeWeil.Money.payLeft _ _ _ q997 _ q1000)
   have q1004 := HeckeWeil.Money.payLeft _ _ _ q982 _ (@HeckeWeil.Money.payRight 1 _ _ q900 q550 (@HeckeWeil.Money.payLeft 1 q901 _ q744 q550 (@HeckeWeil.Money.payLeaf 1 1 q550)))
   let q1005 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q414
   let q1006 := q1005 + q913 + q997
   have q1007 := HeckeWeil.Money.payRight _ _ _ q1006 _ (HeckeWeil.Money.payRight _ _ _ q952 _ q1004)
   have q1009 := HeckeWeil.Money.payRight _ _ _ q1006 _ (@HeckeWeil.Money.payLeft 1 q952 _ q1002 q536 (@HeckeWeil.Money.payRight 1 _ _ q926 q536 (@HeckeWeil.Money.payLeft 1 q649 q895 q951 q536 (HeckeWeil.Money.payLeaf 0 1 q536))))
   have q1010 := HeckeWeil.Money.payRight _ _ _ (q926 + (q895 + q951)) _ (@HeckeWeil.Money.payLeft 1 q1001 _ q982 q552 (@HeckeWeil.Money.payLeft 1 q900 _ _ q552 (@HeckeWeil.Money.payLeaf 1 1 q552)))
   have q1011 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1009 (HeckeWeil.Money.payRight _ _ _ q1006 _ q1010)
   have q1013 := HeckeWeil.Money.payRight _ _ _ q541 _ (HeckeWeil.Money.payLeaf 0 1 q540)
   have q1014 := HeckeWeil.Money.payRight 1 (q895 + q951) q898 q926 q540 (HeckeWeil.Money.payRight _ _ _ q895 _ q1013)
   have q1015 := HeckeWeil.Money.payRight _ _ _ q1006 _ (HeckeWeil.Money.payLeft _ _ _ q1002 _ q1014)
   have q1016 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q527) _ (HeckeWeil.Money.payLeaf 1 1 q22)
   have q1017 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q526) _ q1016
   have q1018 := HeckeWeil.Money.payLeft _ _ _ q997 _ (HeckeWeil.Money.payRight _ _ _ q1005 _ q1017)
   let q1019 := q927 + q1002
   have q1020 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1015 (HeckeWeil.Money.payLeft _ _ _ q1019 _ q1018)
   have q1022 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q1006 q1019 q526 (@HeckeWeil.Money.payLeft 1 _ _ q997 q526 (@HeckeWeil.Money.payRight 1 _ q913 q1005 q526 q910)))
     (HeckeWeil.Money.payLeft _ _ _ q1019 _ q1018)
   let q1023 := q1005 + (q884 + q909)
   have q1024 := HeckeWeil.Money.payRight _ _ _ q1023 _ (@HeckeWeil.Money.payLeft 1 q889 _ q996 q555 (@HeckeWeil.Money.payLeft 1 q887 _ q888 q555 (@HeckeWeil.Money.payLeaf 1 1 q555)))
   have q1026 := HeckeWeil.Money.payRight _ _ _ q1001 _ (@HeckeWeil.Money.payLeft 7799800000 q903 _ q973 q300 (@HeckeWeil.Money.payLeaf 7799800000 7799800000 q300))
   let q1027 := HeckeWeil.Money.scale 2 q555 + q888
   have q1028 := HeckeWeil.Money.payRight _ _ _ (q1023 + (q1027 + q996)) _ (HeckeWeil.Money.payRight _ _ _ q927 _ q1026)
   have q1029 := HeckeWeil.Money.payRight _ _ _ q1023 _ (@HeckeWeil.Money.payRight 7799800000 q996 _ q1027 q15 (@HeckeWeil.Money.payLeft 7799800000 q965 q890 q995 q15 (@HeckeWeil.Money.payLeaf 32200200000 7799800000 q15)))
   have q1030 := HeckeWeil.Money.payLeft _ _ _ (q927 + (q1001 + q974)) _ q1029
   have q1034 := HeckeWeil.Money.payRight _ _ _ q1001 _ (@HeckeWeil.Money.payRight 2 _ q973 q903 q543 (@HeckeWeil.Money.payRight 2 q904 _ q674 q543 (@HeckeWeil.Money.payLeaf 2 2 q543)))
   let q1035 := q1027 + (q890 + q995)
   let q1036 := q1023 + q1035
   have q1037 := HeckeWeil.Money.payRight _ _ _ q1036 _ (HeckeWeil.Money.payRight _ _ _ q927 _ q1034)
   let q1040 := q884 + (HeckeWeil.Money.scale 1 q527 + q882)
   let q1041 := q1005 + q1040
   have q1042 := HeckeWeil.Money.payRight _ _ _ q1041 _ (@HeckeWeil.Money.payRight 1 _ _ q1027 _ (@HeckeWeil.Money.payRight 1 q985 q995 q890 _ q988))
   have q1043 := HeckeWeil.Money.payLeft _ _ _ (q899 + (q1001 + q905)) _ q1042
   have q1044 := HeckeWeil.Money.payLeft _ _ _ q905 _ (@HeckeWeil.Money.payRight 1 _ _ q900 q549 (@HeckeWeil.Money.payRight 1 q744 _ q901 q549 (@HeckeWeil.Money.payLeaf 0 1 q549)))
   let q1045 := q890 + q985
   have q1046 := HeckeWeil.Money.payRight _ _ _ (q1041 + (q1027 + q1045)) _ (HeckeWeil.Money.payRight _ _ _ q899 _ q1044)
   have q1049 := HeckeWeil.Money.payLeft _ _ _ q888 _ (HeckeWeil.Money.payLeaf 1 1 q555)
   have q1050 := HeckeWeil.Money.payRight 1 (q889 + q1045) (q1027 + q1045) q1041 q555 (HeckeWeil.Money.payLeft _ _ _ q1045 _ q1049)
   have q1051 := HeckeWeil.Money.payLeft _ _ _ q907 _ (@HeckeWeil.Money.payRight 1 _ q893 q1041 q544 (@HeckeWeil.Money.payRight 1 q1045 q892 q889 q544 (@HeckeWeil.Money.payRight 1 q985 q891 q890 q544 q980)))
   have q1053 := HeckeWeil.Money.payLeft _ _ _ q893 _ (@HeckeWeil.Money.payLeft 5652316352 q1005 _ q1040 q53 (@HeckeWeil.Money.payRight 5652316352 q414 _ _ q53 (@HeckeWeil.Money.payLeaf 0 5652316352 q53)))
   let q1055 := HeckeWeil.Money.scale 5652316352 q53
   have q1056 := HeckeWeil.Money.payLeft _ _ _ q1040 _ (HeckeWeil.Money.payLeft _ _ _ q1055 _ q999)
   have q1057 := HeckeWeil.Money.payLeft _ _ _ q907 _ (HeckeWeil.Money.payLeft _ _ _ q893 _ q1056)
   have q1058 := HeckeWeil.Money.payLeft _ _ _ q893 _ (@HeckeWeil.Money.payLeft 2147483648 _ q885 q1040 q53 (@HeckeWeil.Money.payRight 2147483648 q1055 _ _ q53 (@HeckeWeil.Money.payLeaf 5652316352 2147483648 q53)))
   have q1059 := HeckeWeil.Money.payScale 1 2147483648 (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1055 + q1040 + q893 + q907) (q885 + q1040 + q893 + q907) q53 (HeckeWeil.Money.payLeft _ _ _ q907 _ q1058)
   have q1065 := fun (q861 : q526 = -q527) (q862 : q529 = HeckeWeil.Money.scale 30200000000 q15) (q863 : q532 = q534) (q864 : q536 = -q532) (q865 : q538 = q298) (q866 : q540 = q541) (q867 : q542 = HeckeWeil.Money.scale 200000 q15)
     (q868 : q543 = HeckeWeil.Money.scale 20000000000 q15) (q869 : q300 = q53) (q870 : q544 = q545) (q871 : q549 = q551) (q872 : q550 = q553) (q873 : q552 = q554) (q874 : q555 = q556) (q875 : q300 ≤ q15) (q876 : q543 ≤ q533)
     (q877 : q527 ≤ q542) (q878 : Real.log j ≤ q549) (q879 : q555 < q544) (q880 : 0 < q53) => have q912 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q908) (HeckeWeil.Money.payLeft _ _ _ q907 _ q911)
     (HeckeWeil.Money.flipEq _ _ q861) :); have q923 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q907 _ q915) q922 (HeckeWeil.Money.weakenEq _ _ q862) :); have q930 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q928
     (HeckeWeil.Money.payRight _ _ _ q920 _ q929) (HeckeWeil.Money.flipEq _ _ q863) :); have q937 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q933 (HeckeWeil.Money.payNeg _ _ _ _ q936) (HeckeWeil.Money.weakenEq _ _ q864) :);
     have q944 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q939 q943 (HeckeWeil.Money.weakenEq _ _ q865) :); have q945 := (HeckeWeil.Money.stepLL _ _ _ q930 (HeckeWeil.Money.stepLL _ _ _ q937 q944) :); have q946 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q912 q923) q945 :); have q954 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q948 q953 (HeckeWeil.Money.weakenEq _ _ q866) :); have q963 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q942 _ q957) q962 (HeckeWeil.Money.weakenEq _ _ q867) :); have q971 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q968 q970 (HeckeWeil.Money.flipEq _ _ q868) :);
     have q979 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q975 q978 (HeckeWeil.Money.flipEq _ _ q869) :); have q991 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q984 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q987 q990)
     (HeckeWeil.Money.weakenEq _ _ q870) :); have q992 := (HeckeWeil.Money.stepLL _ _ _ q971 (HeckeWeil.Money.stepLL _ _ _ q979 q991) :); have q993 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q954 q963) q992 :);
     have q1008 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q998 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1003 q1007) (HeckeWeil.Money.weakenEq _ _ q871) :); have q1012 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1007 q1011
     (HeckeWeil.Money.weakenEq _ _ q872) :); have q1021 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1006 _ q1010) q1020 (HeckeWeil.Money.weakenEq _ _ q873) :);
     have q1025 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1022 (HeckeWeil.Money.payLeft _ _ _ q1019 _ q1024) (HeckeWeil.Money.flipEq _ _ q874) :); have q1031 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1028 q1030 q875 :);
     have q1032 := (HeckeWeil.Money.stepLL _ _ _ q1021 (HeckeWeil.Money.stepLL _ _ _ q1025 q1031) :); have q1033 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1008 q1012) q1032 :);
     have q1038 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1037 (@HeckeWeil.Money.payRight 2 _ _ q1036 q533 (@HeckeWeil.Money.payLeft 2 q927 q899 _ q533 (HeckeWeil.Money.payLeft _ _ _ q898 _ q924))) q876 :);
     have q1039 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q1036 _ q527 (@HeckeWeil.Money.payLeft 1 _ q1023 q1035 q527 (@HeckeWeil.Money.payRight 1 _ _ q1005 q527 (HeckeWeil.Money.payRight _ _ _ q884 _ q883))))
     (@HeckeWeil.Money.payRight 1 _ _ _ q542 (@HeckeWeil.Money.payRight 1 _ _ q899 q542 (@HeckeWeil.Money.payRight 1 q959 q905 q1001 q542 q956))) q877 :); have q1047 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1043 q1046 q878 :);
     have q1048 := (HeckeWeil.Money.stepLL _ _ _ q1038 (HeckeWeil.Money.stepLL _ _ _ q1039 q1047) :); have q1052 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q907 _ q1050) q1051 q879 :);
     have q1054 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 5652316352 _) (HeckeWeil.Money.payLeft _ _ _ q907 _ q1053) q880 :); have q1064 := (fun (q881 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < q557) =>
     have q1060 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1057 q1059 q881 :); have q1061 := (HeckeWeil.Money.stepTT _ _ _ q1052 (HeckeWeil.Money.stepTT _ _ _ q1054 q1060) :); have q1062 := (HeckeWeil.Money.stepLT _ _ _ q1033
     (HeckeWeil.Money.stepLT _ _ _ q1048 q1061) :); have q1063 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q946 q993) q1062 :); (HeckeWeil.Money.crash _ q1063 :) :); (HeckeWeil.Money.refuteLt _ _ q1064 :)
   have q1066 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.A)
   have q1067 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q1068 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
   have q1069 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q1067 q1068)
   have q1070 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q1069
   have q1071 := HeckeWeil.Money.NormLemma.tr _ _ _ q1070 (HeckeWeil.Money.NormLemma.rpnat q14 199999)
   have q1072 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.A))) _ q1066 q1071
   have q1073 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q509) q1072
   have q1074 := HeckeWeil.Money.Translate.yes _ _ q1073 (Param.cap_real u)
   have q1075 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 200000 q270) (HeckeWeil.Money.flipEq _ _ q1074)
   have q1076 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q509) q1075
   have q1082 := fun (q1077 : 0 < q546) (q1078 : 0 ≤ q539) => have q1081 := (fun (q1079 : q21 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1078 q1079) q1077 :); (HeckeWeil.Money.refuteLe _ _ q1081 :)
   have q1088 := fun (q1083 : 0 < q547) (q1084 : 0 ≤ q535) => have q1087 := (fun (q1085 : q546 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1084 q1085) q1083 :); (HeckeWeil.Money.refuteLe _ _ q1087 :)
   have q1093 := fun (q1089 : 0 < q548) => have q1092 := (fun (q1090 : q547 ≤ 0) => have q1091 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q547) q1090 :); (HeckeWeil.Money.absurdLe _ _ q1091 q1089 :) :);
     (HeckeWeil.Money.refuteLe _ _ q1092 :)
   have q1099 := fun (q1094 : 0 < q528 * j) (q1095 : 0 ≤ q528) => have q1098 := (fun (q1096 : j ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1095 q1096) q1094 :); (HeckeWeil.Money.refuteLe _ _ q1098 :)
   have q1100 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q509)
   have q1101 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q509) q1100
   have q1102 := HeckeWeil.Money.Translate.rpowN (Param.X u) (151 * Param.B)
   have q1103 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 151 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 151 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (@HeckeWeil.Money.NormLemma.qp_nat 150) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 150 0 199999999 0 30199999999 0 rfl))
   have q1104 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q1103
   have q1105 := HeckeWeil.Money.NormLemma.tr _ _ _ q1104 (HeckeWeil.Money.NormLemma.rpnat q14 30199999999)
   have q1106 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 151) * Param.B))) _ q1102 q1105
   have q1107 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr j) q1106
   have q1108 := HeckeWeil.Money.NormLemma.tr _ _ _ q1107 (HeckeWeil.Money.NormLemma.ticomm j q528)
   have q1109 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s q509) (HeckeWeil.Money.NormLemma.ticomm s q525)
   have q1110 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr n) q1109
   have q1111 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm n (q525 * s)) (HeckeWeil.Money.NormLemma.tiass q525 s n)
   have q1112 := HeckeWeil.Money.Translate.r_le _ _ _ _ q1108 (HeckeWeil.Money.NormLemma.tr _ _ _ q1110 q1111)
   have q1116 := HeckeWeil.Money.Translate.rdiv (s * Param.P u ^ Param.C) (q530 ^ 2)
   have q1117 := HeckeWeil.Money.Translate.rpowN (Param.P u) Param.C
   have q1118 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q1119 := HeckeWeil.Money.NormLemma.tr _ _ _ q1118 (HeckeWeil.Money.NormLemma.rpnat q14 99)
   have q1120 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q1119
   have q1121 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q1120 (HeckeWeil.Money.NormLemma.qp_nat 19999999)
   have q1122 := HeckeWeil.Money.NormLemma.tr _ _ _ q1121 (HeckeWeil.Money.NormLemma.rpnat q537 19999999)
   have q1123 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 20000000)))) _ q1117 q1122
   have q1124 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q1123
   have q1125 := HeckeWeil.Money.NormLemma.tr _ _ _ q1124 (HeckeWeil.Money.NormLemma.ticomm s q539)
   have q1126 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q530) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q1127 := HeckeWeil.Money.NormLemma.tr _ _ _ q1126 (HeckeWeil.Money.NormLemma.rpnat q530 1)
   have q1128 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q530 2) q1127
   have q1129 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1125 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1128)
   have q1130 := HeckeWeil.Money.NormLemma.tr _ _ _ q1129 (@HeckeWeil.Money.NormLemma.ticomm _ q535)
   have q1131 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr n) (HeckeWeil.Money.NormLemma.tr _ _ _ q1116 q1130)
   have q1132 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm n _) (@HeckeWeil.Money.NormLemma.tr _ _ q547 (@HeckeWeil.Money.NormLemma.tiass q535 _ n) (@HeckeWeil.Money.NormLemma.co₂ _ q535 q535 _ q546
     (@HeckeWeil.Money.NormLemma.rr q535) (@HeckeWeil.Money.NormLemma.tiass q539 s n)))
   have q1133 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q1131 q1132)
   have q1134 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr j) q1133
   have q1136 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q531) (HeckeWeil.Money.DB.evenNN q530 1)
   have q1143 := HeckeWeil.Money.DB.logPosLe _ _ q1075 (HeckeWeil.Money.weakenEq _ _ q1074)
   have q1144 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.B)
   have q1145 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 100 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl))
   have q1146 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q1145
   have q1147 := HeckeWeil.Money.NormLemma.tr _ _ _ q1146 (HeckeWeil.Money.NormLemma.rpnat q14 19999999999)
   have q1148 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.B))) _ q1144 q1147
   have q1149 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q530) q1148
   have q1150 := HeckeWeil.Money.Translate.yes _ _ q1149 (Param.D_real u)
   have q1151 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 20000000000 q270) (HeckeWeil.Money.flipEq _ _ q1150)
   have q1152 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1161 : (∀ (q501 : Fin (Param.cap u)), i = some q501 → (j * Option.elim i q7 fun x => Param.X u ^ (151 * Param.B)) ≤ n * share u s i) := fun (q501 : Fin (Param.cap u)) (q502 : i = some q501) => let q506 := (Option.elim
     (some q501) q7 fun x => Param.X u ^ (151 * Param.B) :); have q507 := (@Option.elim.eq_1 (Fin (Param.cap u)) ℝ q7 (fun x => Param.X u ^ (151 * Param.B)) q501 :); have q508 := (@congrArg _ (ℝ → Prop) _ _ LE.le (@congrArg _ ℝ _ _
     (HMul.hMul j) q507) :); have q512 := (@id ((j * q506 ≤ n * share u s (some q501)) = (q511 ≤ q510)) (congrFun' q508 q510) :); have q1159 := (fun (q503 : height E P ≤ Param.allowance u (some q501)) (q504 : j ≤ 2 * (n * Param.jScale u s
     (some q501))) => have q1157 := (fun (q513 : ¬q511 ≤ q510) => have q1113 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1112 q513) :); have q1114 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.DB.mulNN _ _ q1101 q164) q1113 :); have q1115 := (HeckeWeil.Money.protectCut _ q1099 q1114 (HeckeWeil.Money.DB.evenNN q14 15100000000) :); have q1135 := (HeckeWeil.Money.stepTL _ _ _ q1115
     (HeckeWeil.Money.Translate.yes _ _ q1134 q504) :); have q1137 := (HeckeWeil.Money.protectCut _ q1088 (HeckeWeil.Money.protectCut _ q1093 q1135) q1136 :); have q1138 := (HeckeWeil.Money.protectCut _ q1082 q1137
     (HeckeWeil.Money.DB.evenNN q537 10000000) :); have q1139 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q1076 q1138) q1113 :); have q1140 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.DB.mulPP _ _ q1076 q1138) :); have q1141 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q1093 q1135) :); have q1142 := (HeckeWeil.Money.DB.logPosLe _ _ q1115
     (HeckeWeil.Money.Translate.yes _ _ q1134 q504) :); have q1153 := (HeckeWeil.Money.protectCut _ q860 (HeckeWeil.Money.protectCut _ q1065) q1139 q1140 (HeckeWeil.Money.DB.mulLogP _ _ q1137) q1141
     (HeckeWeil.Money.DB.mulLogP _ _ q1135) q1142 q1143 (HeckeWeil.Money.DB.mulLogP _ _ q1114) q1151 q422 (HeckeWeil.Money.DB.rpLog _ _ _ q324 q325) q360 HeckeWeil.Money.LogConst.upper (@Real.log_exp _) q1152
     (HeckeWeil.Money.DB.powLog q14 20000000000) (HeckeWeil.Money.DB.powLog q14 200000) (HeckeWeil.Money.DB.powLog q537 20000000) (HeckeWeil.Money.DB.powLog q14 100) (Real.log_inv q531) (HeckeWeil.Money.DB.powLog q530 2)
     (HeckeWeil.Money.DB.powLog q14 30200000000) (Real.log_inv q509) :); have q1154 := (HeckeWeil.Money.protectCut _ q523 q1153 (@HeckeWeil.Money.stepTL _ _ q52 (@Real.exp_pos _) q359) :);
     have q1155 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q517 (@HeckeWeil.Money.payZero 10000 _) q1154 :); have q1156 := (HeckeWeil.Money.stepTT _ _ _ q514 (HeckeWeil.Money.stepTL _ _ _ q515 q1155) :); (HeckeWeil.Money.crash _ q1156 :) :);
     (fun (q505 : 650 * allowanceBase E (Param.lvl u (some q501)) P ≤ q506) => Eq.mpr q512 (byContradiction q1157) :) :);
     (@Eq.ndrec (Param.Index u) (some q501) (fun i => height E P ≤ Param.allowance u i → j ≤ 2 * (n * Param.jScale u s i) → let b := Option.elim i q7 fun x => Param.X u ^ (151 * Param.B); 650 * allowanceBase E
        (Param.lvl u i) P ≤ b → j * b ≤ n * share u s i) q1159 i (Eq.symm q502) hp hle hb :)
   exact @Option.casesOn (Fin (Param.cap u)) (fun t => i = t → j * b ≤ n * share u s i) i q500 q1161 rfl)

variable {D : ActData E u} {s : ℝ}

section

variable {K : Amb} [NumberField K] [IsGalois ℚ K]
  {A : Arena E u K} {d : ℕ} [NeZero d] (F : Fixture A d)
  (P : Pt)

def shaft (j : ℕˢ) : HMatrix (HCoord d j) (HCoord d j) K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Block d (delta% ρ.2) ↥K) (fun ρ => Fixture.stem F P (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) (HMatrix (HCoord d j) (HCoord d j) ↥K) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q15 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
         (Grid d)) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q2 i)) q5 q6 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _ (fun i => Grid d × Fin (q2 i))
         (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _ (fun i => Grid d × Fin (q2 i)) q9 q8 :); have q11 := (Transfer.Prog.rep_readType _
         (fun ρ => Matrix ρ.1.2 ρ.2 ↥K) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Block d ρ.2 ↥K) (fun ρ => Fixture.stem F P ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
         (fixed ℕ) Transfer.Prog.empty j) (HMatrix (HCoord d j) (HCoord d j) ↥K) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
       exact Transfer.doneClose _ _ q15))

end

namespace Workshop

variable (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M)
  (i : u.Index)

include W in
lemma js : Sized D.n (u.j D.n s i) (u.jScale s i) :=
  u.j_sized D.large W.pos i
include W in
lemma ks : Sized D.n (u.k D.n s) (s * u.L^2) :=
  u.k_sized D.large W.pos

include W in
lemma coarse (c : ℝ) :
    ((↑(u.j D.n s i + u.k D.n s) : ℝˢ) * std c) ≼ (D.n : ℝˢ) := by
  rw [show (↑(u.j D.n s i + u.k D.n s) : ℝˢ) = u.j D.n s i + (u.k D.n s : ℝˢ) by (suffices q0 : ∀ (capture : ℕ), Nat.cast (upDy (Nat.cast capture * Param.jScale u s i) + upDy (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat
                                                                                    (nat_lit 2)))) = HAdd.hAdd (α := ℝ) (Nat.cast (upDy (Nat.cast capture * Param.jScale u s i))) (Nat.cast (upDy
                                                                                    (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2))))) from (by
                                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                                     let q4 := D.n
                                                                                     let q5 := Param.j u q4 s i
                                                                                     let q6 := Param.k u q4 s
                                                                                     let q7 := q5 + q6
                                                                                     let q16 : (Hy ℝ) := hnatCast q5
                                                                                     have q17 := @instAddHy._proof_1 ℝ Real.instAdd q16 (hnatCast q6)
                                                                                     have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _
                                                                                       (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
                                                                                       (Param.jScale u s i)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i_1 => upDy (Nat.cast
                                                                                       (q2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
                                                                                       (s * Param.L u ^ 2)) _ q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => upDy (Nat.cast
                                                                                       (q2 i) * (s * Param.L u ^ 2))) q10 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q5 q6) _ q12 :);
                                                                                       have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i) + upDy (Nat.cast
                                                                                       (q2 i_1) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                       (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q14 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q10 :);
                                                                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q16 _ (fun i_1 => Nat.cast (upDy (Nat.cast (q2 i_1) * Param.jScale u s i)))
                                                                                       (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _
                                                                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q1) q11) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                                       (fixed ℝ) _ (hnatCast q6) _ (fun i => Nat.cast (upDy (Nat.cast (q2 i) * (s * Param.L u ^ 2)))) q19 q20 :); have q22 := (Transfer.tr_eq _ _
                                                                                       (hnatCast q7) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q21) :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0
                                                                                       (q2 q23)) :); (Transfer.doneBase q1 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
                                                                                     exact Transfer.doneClose _ _ q27); intro capture); simp]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast (Param.j u D.n s i)
   let q4 : (Hy ℝ) := hnatCast (Param.k u D.n s)
   let q5 := q3 + q4
   let q6 := q5 * std c
   let q7 : (Hy ℝ) := hnatCast D.n
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.two q10
   let q12 : (Tropic.Basis q10) := { base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h => std c)
     (Tropic.fork q10 5 (fun h => q4) fun h => q3)) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q12 6 q3 13 rfl rfl) _ _ (Tropic.spot_intro q10 q12 5 q4 13 rfl rfl) _ _ (Tropic.spot_intro q10 q12 3 q5 13 rfl rfl) (@Eq.refl (Hy ℝ) q5)
   have q14 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q20 := Tropic.spot_intro q10 q12 2 (Tropic.Step.one q10) 13 rfl rfl
   have q21 := Tropic.Mag.ofOne q10 q12 (Tropic.Pack.spot (Nat.pow 13 2)) q20
   have q22 := Tropic.Mag.negUnit q10 q12 (Tropic.Pack.spot (Nat.pow 13 2)) q21
   have q23 := Tropic.Mag.ofUnit q10 q12 q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q22
   have q42 := Tropic.checked q10 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
   have q44 := fun (q1 : ¬Grow 2 q6 q7) => have q18 := (fun (q16 : Tropic.Good q10 false false q5) => Tropic.Step.cmp_z q10 q11 q6 q7 q1 (Tropic.Step.prod_left q10 q5 (std c) q6 rfl q16) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _
     (@Tropic.Mag.ofUnit q10 q12 q11 _ (@Tropic.Mag.ofMul q10 q12 q5 _ (Tropic.spot_intro q10 q12 3 q5 13 rfl rfl) _ _ (@Tropic.spot_intro q10 q12 4 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q10 q12 1 q6 13 rfl rfl) rfl
     (@Tropic.Step.cmp_z q10 q11 q6 q7 q1))) :); have q28 := (fun (q26 : Tropic.Good q10 false false (std c)) => Tropic.Step.cmp_z q10 q11 q6 q7 q1 (Tropic.Step.prod_right q10 q5 (std c) q6 rfl q26) :);
     have q29 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q12 4 (std c) 13 rfl rfl) _ _ q20 (@And.left _ _ (@trop_std c)) q28 (Tropic.Mag.rootMark q10 q11) :); have q33 := (fun (q15 : Tropic.Cmp q10 q11 q5 q3) =>
     have q19 := (Tropic.Step.cmp_link q10 q11 q3 q7 (Sized.bdd (@js E u D s W i)) (Tropic.Step.cmp_link _ _ _ _ q15 q18) :); have q25 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q12 6 q3 13 rfl rfl) _ _
     (Tropic.spot_intro q10 q12 0 q7 13 rfl rfl) (Sized.bdd (@js E u D s W i)) (Tropic.Step.cmp_link _ _ _ _ q15 q18) (Tropic.Mag.rootMark q10 q11) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q12 3 q5 13 rfl rfl) _ _
     (Tropic.spot_intro q10 q12 6 q3 13 rfl rfl) q15 q18 (Tropic.Mag.rootMark q10 q11) :); have q31 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) :); have q32 := (Tropic.Mag.forceOut _ _ _ q11 _ _
     (Tropic.spot_intro q10 q12 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q10 q12 1 q6 13 rfl rfl) q1 q19 _ (Tropic.Mag.plus _ _ _ _ q24 _ q31) (@Tropic.checked q10 q12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :);
     have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q12 6 q3 13 rfl rfl) q33 :); have q38 := (fun (q8 : ¬Tropic.Cmp q10 q11 q5 q4) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q10 q12 5 q4 13 rfl rfl) q8 :); have q36 := (Tropic.Lin.plus q10 q12 false q5 (Tropic.Pack.spot (Nat.pow 13 6)) q34 (Tropic.Pack.spot (Nat.pow 13 5)) q35 :); (Tropic.Lin.finish q10 q12 false q5 false
     (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q10 _ 3 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q36) 0 (@Tropic.checked q10 q12 _ 13 rfl rfl) q18 :) :);
     have q39 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q38) q18 :); have q40 := (Tropic.Step.cmp_link q10 q11 q4 q7 (Sized.bdd (@ks E u D s W)) q39 :); have q41 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.plus q10 q12 q11 _
     (@Tropic.Mag.weak q10 q12 q11 q11 q4 _ (Tropic.spot_intro q10 q12 5 q4 13 rfl rfl) q7 _ (Tropic.spot_intro q10 q12 0 q7 13 rfl rfl) (Sized.bdd (@ks E u D s W)) q39 (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.plus q10 q12 q11 _ q29 _
     (@Tropic.Mag.weak q10 q12 q11 q11 q5 _ (Tropic.spot_intro q10 q12 3 q5 13 rfl rfl) q4 _ (Tropic.spot_intro q10 q12 5 q4 13 rfl rfl) (byContradiction q38) q18 (Tropic.Mag.rootMark q10 q11)))) :);
     have q43 := (Tropic.Mag.forceOut _ _ _ q11 _ _ (Tropic.spot_intro q10 q12 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q10 q12 1 q6 13 rfl rfl) q1 q40 _ q41 q42 :); (Tropic.Mag.finish _ _ q43 :)
   exact byContradiction q44)

lemma both_fst : hpSub (W.both i) hpFst = W.station i := hpPair_fst _

lemma raw_pure (P a) : (W.raw S i P a).Pure := by rw [raw_mount]; exact mount_pure

lemma raw_on (P a) : OnPort (W.both i) (W.raw S i P a) := ⟨_,rfl⟩

variable {P : Pt} (hp : (S.fixture i).Site P)

include hp

lemma raw_rat (a) : (W.raw S i P a).Rat D.n := by
  obtain ⟨c,hc⟩ := hp.forward_tag a
  rw [raw_mount,mount_apply]
  apply HTag.rat _ (W.coarse i c)
  have hj := (W.js i).dyadic
  (suffices q0 : ∀ (capture : ℕ), (∃ (k : ℕ), upDy (Nat.cast capture * Param.jScale u s i) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) k) → Tag (ι := (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) × Fin (upDy
     (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2))))) (Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast capture * Param.jScale u s i)) (upDy (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2))))) (Nat.cast
     (upDy (Nat.cast capture * Param.jScale u s i) + upDy (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2)))) * c) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q12 := Param.j u q4 s i
      let q26 := Param.k u q4 s
      let q31 := ProdObj (Station u q4 s i) (Probe u q4 s)
      have q35 := @ActData.nf E u D
      have q36 := @ActData.gal E u D
      have q37 := Param.instNeZeroNatLvl u i
      let q39 := q12 + q26
      let q40 : (Hy ℝ) := hnatCast q39
      let q47 := q40 * std c
      have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q13 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
        (Param.jScale u s i)) _ q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q5 _ q7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℕ _)) q8) :); (Transfer.tr_eq _ _ q12 _ _ _ q10 q11 :) :); have q14 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => q12 = 2 ^ k) (fun i_1 k => upDy (Nat.cast
        (q2 i_1) * Param.jScale u s i) = Nat.cast 2 ^ k) (@Transfer.tr_std q1 Type ℕ) q13 :); have q52 := (fun (q15 : Reidx q1) (q16 : ∀ (i_1 : ShelfModel.Sample), ∃ k, upDy (Nat.cast (q2
        (q15.run i_1)) * Param.jScale u s i) = Nat.cast 2 ^ k) => have q17 := (@Transfer.tr_std q15.stage Type (Grid (Param.lvl u i)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid
        (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q15.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q2
        (q15.run i_1)) * Param.jScale u s i)) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15))) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (HFin q12) _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) q18 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Station u q4 s i) _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i)))
        (@Transfer.Prog.models_empty q15.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2)) _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => upDy (Nat.cast (q2
        (q15.run i)) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty q15.stage) q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (Probe u q4 s) _ (fun i => Fin (upDy (Nat.cast (q2 (q15.run i)) * (s * Param.L u ^ 2)))) q23 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2
        (q15.run i_1)) * (s * Param.L u ^ 2)))) (@Transfer.Prog.models_empty q15.stage) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 E u M D s S i P a) _ q33 :); have q38 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ↥D.K)
        (HMatrix q31 q31 ↥D.K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q31) (rawMat S i P a) (fun i_1 => ⟨PUnit.unit, (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2
        (q15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2)))⟩) (fun i_1 => Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i)) (upDy (Nat.cast
        (q2 (q15.run i_1)) * (s * Param.L u ^ 2)))) q32 q34 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12 q26) _ (@Transfer.Prog.models_push _ _ _ _ _ q26 _ _ q19 q25) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i_1 => upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i) + upDy (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2)))
        (@Transfer.Prog.models_empty q15.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q39) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q40 _ (fun i_1 =>
        Nat.cast (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i) + upDy (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2)))) (@Transfer.Prog.models_empty q15.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (std c) _ (fun i => c) q44 (@Transfer.tr_std q15.stage ℝ c) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q40 (std c)) _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ q47 _ (fun i_1 => Nat.cast (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i) + upDy (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2))) * c) q38 q46 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Tag ρ.1.2 ρ.2) _ _ q48 :); have q51 := (Transfer.finish (HTag (A := q31) (rawMat S i P a) q47) _ q49 (fun (q50 : ShelfModel.Sample) => q0 _ (q16 q50)) :); (Transfer.doneBase q15.stage _ q51 :) :);
        (Transfer.dischargeProof _ _ _ hj _ q14 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q53 :)
      exact Transfer.doneClose _ _ q55); clear hj; intro capture hj)
  exact hc hj _

lemma term_rat (a) : (W.term l S i P a).Rat D.n :=
  ((W.bend_inv_good l S i).rat.mul (W.raw_rat S i hp a)).mul (W.bend_good l S i).rat

lemma raw_center :
    W.raw S i P none = mount D.script (W.station i) (shaft (S.fixture i) P (u.j D.n s i)) := by
  have e : rawMat (s := s) S i P none = hpInflate hpFst (shaft (S.fixture i) P _) := by
    have hj := (W.js i).dyadic
    (suffices q0 : ∀ (capture : ℕ), (∃ (k : ℕ), upDy (Nat.cast capture * Param.jScale u s i) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) k) → Eq (α := Matrix ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) × Fin
       (upDy (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2))))) ((Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K)
       (Fixture.forward (Switch.fixture S i) P none (upDy (Nat.cast capture * Param.jScale u s i)) (upDy (Nat.cast capture * (s * Param.L u ^ OfNat.ofNat (nat_lit 2))))) (Port.infM Port.fst (Fixture.stem (Switch.fixture S i) P (upDy
       (Nat.cast capture * Param.jScale u s i)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q12 := Param.j u q4 s i
        let q19 := HCoord (Param.lvl u i) q12
        let q20 := Probe u q4 s
        let q21 := ProdObj q19 q20
        have q22 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q23 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q22)
        have q24 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q23
        have q25 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q24
        have q26 := @ActData.nf E u D
        have q27 := @ActData.gal E u D
        have q28 := Param.instNeZeroNatLvl u i
        let q29 := shaft (Switch.fixture S i) P q12
        have q30 := @hpInflate._proof_1 q21 q19 ↥D.K (ZeroMemClass.zero D.K) hpFst q29
        let q32 := GermKit.U.standard Type
        let q48 := HP q21 q19
        let q49 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q32 Transfer.Prog.empty q21) q19
        let q61 := HMatrix q19 q19 ↥D.K
        have q65 := fun (q51 : ShelfModel.Stage) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q51)
          (@Transfer.tr_std q51 Type (Grid (Param.lvl u i))) :); have q63 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q51 q12 q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ q52
          (@Transfer.Prog.models_empty q51) q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ (HFin q12) _ (fun i => Fin (q52 i)) q55 (@Transfer.Prog.rep_readType q51 _ _ _ _ q54) :);
          have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ q19 _ (fun i_1 => Grid (Param.lvl u i) × Fin (q52 i_1))
          (@Transfer.Prog.models_empty q51) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ q19 _ (fun i_1 => Grid (Param.lvl u i) × Fin (q52 i_1)) q58 q57 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q59 :); have q62 := (@Transfer.Prog.fits q51 ((_ : PUnit.{1}) × ℕ) (fun ρ => Block (Param.lvl u i) ρ.2 ↥D.K) (fun ρ => Fixture.stem (Switch.fixture S i) P ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty q12) q61 (fun i => ⟨PUnit.unit, q52 i⟩) q54 q60 :); (Transfer.doneBase q51 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type ℕ) q63 :)
        have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q13 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
          (Param.jScale u s i)) _ q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q5 _ q7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℕ _)) q8) :); (Transfer.tr_eq _ _ q12 _ _ _ q10 q11 :) :); have q14 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => q12 = 2 ^ k) (fun i_1 k => upDy (Nat.cast
          (q2 i_1) * Param.jScale u s i) = Nat.cast 2 ^ k) (@Transfer.tr_std q1 Type ℕ) q13 :); have q71 := (fun (q15 : Reidx q1) (q16 : ∀ (i_1 : ShelfModel.Sample), ∃ k, upDy (Nat.cast (q2
          (q15.run i_1)) * Param.jScale u s i) = Nat.cast 2 ^ k) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :);
          have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 E u M D s S i P none) _ q17 :); have q31 := (@Transfer.tr_std q15.stage Type (Grid (Param.lvl u i)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _
          (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q15.stage) q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q2
          (q15.run i_1)) * Param.jScale u s i)) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15))) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ (HFin q12) _ (fun i_1 => Fin
          (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) q33 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ q19 _ (fun i_1 =>
          Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) (@Transfer.Prog.models_empty q15.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q15.run i))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Param.k u q4 s) _ (fun i => upDy (Nat.cast (q2 (q15.run i)) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty q15.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ q20 _ (fun i => Fin (upDy (Nat.cast (q2 (q15.run i)) * (s * Param.L u ^ 2)))) q38 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ q21 _ (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2
          (q15.run i_1)) * (s * Param.L u ^ 2)))) (@Transfer.Prog.models_empty q15.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ q19 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2
          (q15.run i_1)) * Param.jScale u s i))) q45 q37 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 q19 q20) _ q43 :); have q50 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          Port ρ.1.2 ρ.2) q48 q49 hpFst (fun i_1 => ⟨⟨PUnit.unit, (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2)))⟩, Grid
          (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))⟩) (fun i_1 => Port.fst) q46 q47 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q34 :);
          have q67 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q61 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          Port ρ.1.2 ρ.2) q48 q49 hpFst) q29 (fun i_1 => ⟨⟨⟨PUnit.unit, (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2)))⟩, Grid
          (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))⟩, Port.fst⟩) (fun i_1 => Fixture.stem (Switch.fixture S i) P (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) q50 q66 :);
          have q68 := (Transfer.tr_eq _ _ (rawMat S i P none) (hpInflate hpFst q29) _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q67) :); have q70 := (Transfer.finish _ _ q68 (fun (q69 : ShelfModel.Sample) => q0 _ (q16 q69)) :);
          (Transfer.doneBase q15.stage _ q70 :) :); (Transfer.dischargeProof _ _ _ hj _ q14 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q72 :)
        exact Transfer.doneClose _ _ q74); clear hj; intro capture hj)
    ext x y : 2
    rw [hp.forward_none hj,Port.infM,Port.vary,Matrix.of_apply]
    rcases x with ⟨_,_⟩; rcases y with ⟨_,_⟩; simp [Port.Fiber,Port.fst]
  rw [raw_mount,e,
    mount_apply, ← Op.inflate_ofMatrix, ← Op.inflate_subport, both_fst,mount_apply]

lemma raw_station : OnPort (W.station i) (W.raw S i P none) := by
  rw [W.raw_center S i hp]; exact mount_on

omit hp

lemma term_zero : W.term l S i 0 none = 1 := by
  have H : shaft (S.fixture i) 0 (u.j D.n s i) = 1 := by
    have hj := (W.js i).dyadic
    (suffices q0 : ∀ (capture : ℕ), (∃ (k : ℕ), upDy (Nat.cast capture * Param.jScale u s i) = Nat.cast (nat_lit 2) ^ k) → @Eq (Matrix (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) (Grid (Param.lvl u i) × Fin
       (upDy (Nat.cast capture * Param.jScale u s i))) ↥D.K) (Fixture.stem (Switch.fixture S i) 0 (upDy (Nat.cast capture * Param.jScale u s i))) (@OfNat.ofNat (Matrix (Grid (Param.lvl u i) × Fin (upDy
       (Nat.cast capture * Param.jScale u s i))) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) ↥D.K) (nat_lit 1) (@One.toOfNat1 (Matrix (Grid (Param.lvl u i) × Fin (upDy
       (Nat.cast capture * Param.jScale u s i))) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) ↥D.K) (@Matrix.one (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) ↥D.K (@inferInstance
       (DecidableEq (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i)))) (fun (a : Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) => fun (b : Grid (Param.lvl u i) × Fin (upDy
       (Nat.cast capture * Param.jScale u s i))) => @instDecidableEqProd (Grid (Param.lvl u i)) (Fin (upDy (Nat.cast capture * Param.jScale u s i))) inferInstance inferInstance a b)) _ _))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 := Param.j u D.n s i
        let q20 := Param.lvl u i
        let q21 := fixed (Grid q20)
        let q23 := HFin q11
        let q26 := HCoord q20 q11
        have q30 := @ActData.nf E u D
        have q31 := @ActData.gal E u D
        have q32 := Param.instNeZeroNatLvl u i
        have q36 := fun (q16 : ShelfModel.Stage) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun i => Grid q20) (@Transfer.Prog.models_empty q16) (@Transfer.tr_std q16 Type (Grid q20)) :);
          have q34 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 q11 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ q17 (@Transfer.Prog.models_empty q16) q18 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => Fin (q17 i)) q22 (@Transfer.Prog.rep_readType q16 _ _ _ _ q19) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ (fun i => Grid q20 × Fin (q17 i)) (@Transfer.Prog.models_empty q16) q25 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q26 _ (fun i => Grid q20 × Fin (q17 i)) q27 q25 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q28 :);
          have q33 := (@Transfer.Prog.fits q16 ((_ : PUnit.{1}) × ℕ) (fun ρ => Block q20 ρ.2 ↥D.K) (fun ρ => Fixture.stem (Switch.fixture S i) 0 ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11)
          (HMatrix q26 q26 ↥D.K) (fun i => ⟨PUnit.unit, q17 i⟩) q19 q29 :); (Transfer.doneBase q16 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q34 :)
        have q39 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q40 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q39)
        have q41 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q40
        have q42 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q41
        have q43 := @SubsemiringClass.addSubmonoidWithOneClass _ _ _ _ q40
        have q44 := @AddSubmonoidWithOneClass.toOneMemClass _ _ _ _ q43
        have q45 := @HMatrix.instOneElOfZero._proof_1 q26 ↥D.K instHIdxProdObj (ZeroMemClass.zero D.K) (OneMemClass.one D.K)
        have q50 := @instHIdxProdObj._proof_2 q21 q23 (instHIdxFixedOfFintypeOfDecidableEq (Grid q20)) (instHIdxHFin q11)
        have q51 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (Grid q20) (fun a b => Subtype.instDecidableEq a b)
        have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 D.n q2) => have q12 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 D.n
          (Param.jScale u s i)) _ q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ q11 _ _ _ q9 q10 :) :); have q13 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => q11 = 2 ^ k) (fun i_1 k => upDy (Nat.cast
          (q2 i_1) * Param.jScale u s i) = Nat.cast 2 ^ k) (@Transfer.tr_std q1 Type ℕ) q12 :); have q60 := (fun (q14 : Reidx q1) (q15 : ∀ (i_1 : ShelfModel.Sample), ∃ k, upDy (Nat.cast (q2
          (q14.run i_1)) * Param.jScale u s i) = Nat.cast 2 ^ k) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i_1 => upDy (Nat.cast (q2 (q14.run i_1)) * Param.jScale u s i))
          (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 D.n (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage)
          (@Rep.reidx q1 _ _ _ q2 q3 q14))) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q37 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun i =>
          Grid q20) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type (Grid q20)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q2
          (q14.run i_1)) * Param.jScale u s i))) q46 (@Transfer.Prog.rep_readType _ _ _ _ _ q37) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q26 _ (fun i_1 => Grid q20 × Fin (upDy (Nat.cast (q2 (q14.run i_1)) * Param.jScale u s i))) (@Transfer.Prog.models_empty q14.stage) q48 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ q51 _
          (@Transfer.Prog.models_empty q14.stage) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q21) _ idxDec _ (fun i => inferInstance) q47 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
          (instHIdxHFin._proof_2 q11) _ q37 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q23) _ idxDec _ (fun i_1 => inferInstance) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
          DecidableEq ρ.2) (DecEqObj q26) _ idxDec _ (fun i_1 => inferInstance) q49 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q55) :); have q57 := (Transfer.tr_eq _ _ (shaft (Switch.fixture S i) 0 q11) _ _ _ q38
          (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q56) :); have q59 := (Transfer.finish _ _ q57 (fun (q58 : ShelfModel.Sample) => q0 _ (q15 q58)) :); (Transfer.doneBase q14.stage _ q59 :) :);
          (Transfer.dischargeProof _ _ _ hj _ q13 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q61 :)
        exact Transfer.doneClose _ _ q63); clear hj; intro capture hj)
    exact (S.fixture i).stem_zero hj
  rw [term,W.raw_center S i (S.fixture i).zero,H,map_one,mul_one]
  exact Ring.inverse_mul_cancel _ (W.bend_unit ..)

lemma raw_clears (σ : D.script.Br) (h : Normal E u) :
    Clears D.n (share u s i) (W.raw S i (S.z i σ) none) := by
  have hz := S.site_z i σ
  rw [W.raw_center S i hz,mount_apply]
  apply HTag.clears
  have hj := (W.js i).dyadic
  have he := (W.js i).upper
  (suffices q0 : ∀ (capture : ℕ), (∃ (k : ℕ), upDy (Nat.cast capture * Param.jScale u s i) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) k) → Nat.cast (upDy (Nat.cast capture * Param.jScale u s i)) ≤ Nat.cast
     (nat_lit 2) * (Nat.cast capture * Param.jScale u s i) → Tag (ι := Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))) (Fixture.stem (Switch.fixture S i) (S.z i σ) (upDy (Nat.cast capture * Param.jScale u s i)))
     (Nat.cast capture * share u s i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q9 := Param.jScale u s i
      let q13 := Param.j u q4 s i
      let q20 := fixed ℝ
      have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q23 : (Hy ℝ) := hnatCast q4
      let q24 := q23 * std q9
      let q38 := GermKit.U.standard Type
      let q44 := Station u q4 s i
      let q53 := HCoord (Param.lvl u i) q13
      have q57 := @ActData.nf E u D
      have q58 := @ActData.gal E u D
      have q59 := Param.instNeZeroNatLvl u i
      have q63 := fun (q46 : ShelfModel.Stage) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q46) (@Transfer.tr_std q46 Type
        (Grid (Param.lvl u i))) :); have q61 := (fun (q47 : ShelfModel.Sample → ℕ) (q48 : Rep q46 q13 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q47 (@Transfer.Prog.models_empty q46) q48 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ (HFin q13) _ (fun i => Fin (q47 i)) q50 (@Transfer.Prog.rep_readType q46 _ _ _ _ q49) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ q53 _ (fun i_1 => Grid (Param.lvl u i) × Fin (q47 i_1)) (@Transfer.Prog.models_empty q46) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ q53 _
        (fun i_1 => Grid (Param.lvl u i) × Fin (q47 i_1)) q54 q52 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q55 :); have q60 := (@Transfer.Prog.fits q46 ((_ : PUnit.{1}) × ℕ) (fun ρ => Block
        (Param.lvl u i) ρ.2 ↥D.K) (fun ρ => Fixture.stem (Switch.fixture S i) (S.z i σ) ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q13) (HMatrix q53 q53 ↥D.K) (fun i => ⟨PUnit.unit, q47 i⟩) q49 q56 :);
        (Transfer.doneBase q46 _ q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type ℕ) q61 :)
      let q65 := shaft (Switch.fixture S i) (S.z i σ) q13
      have q67 := @instMulHy._proof_1 ℝ Real.instMul q23 (std (share u s i))
      let q70 := q23 * std (share u s i)
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q14 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 q9) _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q5 _ q7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℕ _)) q8) :); (Transfer.tr_eq _ _ q13 _ _ _ q11 q12 :) :); have q15 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => q13 = 2 ^ k) (fun i k => upDy (Nat.cast
        (q2 i) * q9) = Nat.cast 2 ^ k) (@Transfer.tr_std q1 Type ℕ) q14 :); have q77 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), ∃ k, upDy (Nat.cast (q2 (q16.run i)) * q9) = Nat.cast 2 ^ k) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q16.run i)) * q9)) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q9) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx q1 _ _ _ q2 q3 q16))) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q13) _ q18 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (hnatCast q13) _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q16.run i)) * q9))) (@Transfer.Prog.models_empty q16.stage) q19 :); have q25 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q20 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℝ (Nat.cast 2)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q16.run i))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ q23 _
        (fun i => Nat.cast (q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (std q9) _ (fun i => q9) q28 (@Transfer.tr_std q16.stage ℝ q9) :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q23 (std q9)) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ q24 _ (fun i => Nat.cast (q2 (q16.run i)) * q9) q25 q30 :);
        have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q24) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (2 * q24) _ (fun i => Nat.cast 2 * (Nat.cast (q2
        (q16.run i)) * q9)) q21 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q76 := (fun (q35 : Reidx q16.stage) (q36 : ∀ (i : ShelfModel.Sample), Nat.cast (upDy (Nat.cast (q2 (q16.run
        (q35.run i))) * q9)) ≤ Nat.cast 2 * (Nat.cast (q2 (q16.run (q35.run i))) * q9)) => have q37 := (@Transfer.tr_std q35.stage Type (Grid (Param.lvl u i)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ (fixed (Grid
        (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q35.stage) q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q16.run (q35.run i))) * q9))
        (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ _ _
        (Rep.reidx q3 q16) q35))) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ (HFin q13) _ (fun i => Fin (upDy (Nat.cast (q2 (q16.run
        (q35.run i))) * q9))) q39 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ q44 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy
        (Nat.cast (q2 (q16.run (q35.run i_1))) * q9))) (@Transfer.Prog.models_empty q35.stage) q43 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q40 :); have q66 := (@Transfer.Prog.models_push q35.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) (HMatrix q44 q44 ↥D.K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q38 Transfer.Prog.empty q44) q65 (fun i_1 => ⟨PUnit.unit, Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2
        (q16.run (q35.run i_1))) * q9))⟩) (fun i_1 => Fixture.stem (Switch.fixture S i) (S.z i σ) (upDy (Nat.cast (q2 (q16.run (q35.run i_1))) * q9))) q45 q64 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ q23 _ (fun i =>
        Nat.cast (q2 (q16.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q20 (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q16) q35))) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ (std (share u s i)) _ (fun i_1 => share u s i) q68 (@Transfer.tr_std q35.stage ℝ
        (share u s i)) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ q70 _ (fun i_1 => Nat.cast (q2 (q16.run (q35.run i_1))) * share u s i) q66 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q69) :);
        have q72 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q71 :); have q74 := (fun (q73 : ShelfModel.Sample) => q0 _ (q17 (q35.run q73)) (q36 q73) :); (Transfer.doneBase q35.stage _ (Transfer.finish
        (HTag q65 q70) _ q72 q74) :) :); (Transfer.dischargeProof _ _ _ he _ q34 q76 :) :); (Transfer.dischargeProof _ _ _ hj _ q15 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q78 :)
      exact Transfer.doneClose _ _ q80); clear hj he; intro capture hj he)
  exact (hz.stem_tag hj).mono (allowance_limit h W.pos i _ (S.z_height i σ)
    (Nat.cast_nonneg _) he (Nat.cast_nonneg _))

lemma term_clears (σ : D.script.Br) (h : Normal E u) :
    Clears D.n (share u s i) (W.term l S i (S.z i σ) none) := by
  rw [term,bend_eq,Arch.Frame.bend_inverse]
  have H g : Clears D.n 0 ((W.hubFrame i).bend g) :=
    Clears.free (Arch.Frame.bend_good ..) (Arch.Frame.bend_cost ..)
  exact (((H _).mul (W.raw_clears S i σ h)).mul (H _)).mono (by simp)

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
