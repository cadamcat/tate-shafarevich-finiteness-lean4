-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.EC.Torus
public import OAI.NumberTheory.HeckeWeil.Money

/-!
## Padded partitions on the standard torus

Apart from a small fraction of the sample points, points close to a sample
point have the same label as it. Use balls at a grid of centers and one of
finitely many choices of common radius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Classical Finset

lemma grid_cover (d : ℕ) [NeZero d] (P : Pt) :
    ∃ t : Grid d, dist P t.val ≤ (1/2:ℝ)/d := by
  let a := Z.frac d (d • P).up
  have ha : d • a = (d • P).up := Z.nsmul_frac ..
  have ht : d • (P - pr a) = 0 := by rw [smul_sub, ← map_nsmul, ha, pr_up, sub_self]
  refine ⟨⟨_, ht⟩, ?_⟩
  change dist P (P-pr a) ≤ _
  rw [dist_eq_norm, sub_sub_cancel]
  apply (norm_pr_le a).trans
  rw [le_div_iff₀ (by exact_mod_cast NeZero.pos d), mul_comm, ← Real.norm_natCast,
    ← norm_smul, Nat.cast_smul_eq_nsmul, ha, Pt.norm_up]
  exact Pt.norm_le _

variable {ι : Type*} [Fintype ι] {ε R : ℝ}

/-- A finer net. -/
lemma grid_net (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ (d : ℕ) (_ : NeZero d) (f : Pt → Grid d),
      (∀ P, dist P (f P).val ≤ R) ∧ (Fintype.card (Grid d) : ℝ) ≤ 4 / R ^ 2 := by
  let d := ⌈1/R⌉₊
  let : NeZero d := ⟨by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := -R⁻¹
                         have q3 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q2) _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹))
                         let q4 : ℝ := Int.cast ⌊q2⌋
                         let q5 := HeckeWeil.Money.scale 1 q4
                         let q6 := -q4
                         let q7 := HeckeWeil.Money.scale 1 q6
                         let q8 := max q6 0
                         let q9 := HeckeWeil.Money.scale 1 q8
                         let q10 := q7 + q9
                         let q11 := q5 + q10
                         have q12 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q3)
                         have q13 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q2)
                         have q14 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _))) q12 q13
                         have q15 := HeckeWeil.Money.payLeft _ _ _ q10 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                         let q16 := HeckeWeil.Money.scale 2 q4
                         let q17 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 0 q2
                         have q18 := HeckeWeil.Money.payRight 1 q11 (q16 + q10) q17 q4 q15
                         have q19 := HeckeWeil.Money.payLeft _ _ _ q9 _ (HeckeWeil.Money.payLeaf 1 1 q6)
                         let q20 := HeckeWeil.Money.scale 2 q6
                         have q21 := HeckeWeil.Money.payRight 1 q10 (q20 + q9) q16 q6 q19
                         have q22 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q6)
                         have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q18) (HeckeWeil.Money.payRight _ _ _ q17 _ q21) q22
                         let q24 := HeckeWeil.Money.scale 0 q8
                         have q25 := HeckeWeil.Money.payRight 1 q24 q9 q20 q8 (HeckeWeil.Money.payLeaf 0 1 q8)
                         have q26 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payRight _ _ _ q16 _ q25)
                         have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 R) (HeckeWeil.Money.NormLemma.ti1' (R⁻¹))
                         have q28 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q27)
                         have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil (1 / R)) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q28)
                         have q30 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q29 (HeckeWeil.Money.NormLemma.rr 0)
                         have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil (1 / R)) q30
                         have q32 := HeckeWeil.Money.Translate.n_eq _ _ _ _ q31 HeckeWeil.Money.Translate.nzero
                         let q36 := q20 + q24
                         have q37 := HeckeWeil.Money.payLeft _ _ _ q36 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                         have q38 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 R⁻¹) _ (HeckeWeil.Money.payLeaf 0 1 q2)
                         have q39 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q17 _ q37) (HeckeWeil.Money.payLeft _ _ _ (q5 + q36) _ q38) (HeckeWeil.Money.DB.floorA q2)
                         have q40 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeaf 1 1 q6)
                         let q41 := q7 + q24
                         let q42 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 1 q2
                         have q43 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payRight 1 q41 q36 q5 q6 q40)
                         have q44 := HeckeWeil.Money.payRight _ _ _ q7 _ (HeckeWeil.Money.payLeaf 0 1 q8)
                         have q45 := HeckeWeil.Money.payRight 1 (q5 + q41) q11 q42 q8 (HeckeWeil.Money.payRight 1 q41 q10 q5 q8 q44)
                         have q46 := HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q45 (HeckeWeil.Money.DB.maxA q6 0)
                         have q47 := HeckeWeil.Money.stepLT _ _ _ q46 (@HeckeWeil.Money.payLt 0 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q42 _ q11 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                           (HeckeWeil.Money.payLeaf 0 1 (R⁻¹)))) (@HeckeWeil.Money.DB.Same.pos R _ (@HeckeWeil.Money.DB.invSame R) hR))
                         have q49 := fun (q1 : ¬d ≠ 0) => have q33 := (HeckeWeil.Money.Translate.yes _ _ q32 (HeckeWeil.Money.Translate.nnpos _ q1) :); have q34 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q26 (@HeckeWeil.Money.payZero 1 _)
                           (HeckeWeil.Money.weakenEq _ _ q33) :); have q35 := (HeckeWeil.Money.stepLL _ _ _ q14 (HeckeWeil.Money.stepLL _ _ _ q23 q34) :); have q48 := (HeckeWeil.Money.stepLT _ _ _ q35
                           (HeckeWeil.Money.stepLT _ _ _ q39 q47) :); (HeckeWeil.Money.crash _ q48 :)
                         exact byContradiction q49)⟩
  choose f hf using grid_cover d
  exact ⟨d, inferInstance, f, fun P => (hf P).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q3 := -R⁻¹
                                                         let q4 : ℝ := Int.cast ⌊q3⌋
                                                         let q5 := -q4
                                                         let q6 := max q5 0
                                                         let q7 := q6⁻¹
                                                         let q8 := Real.log q7
                                                         let q9 := HeckeWeil.Money.scale 10000 q8
                                                         have q10 := HeckeWeil.Money.payLeft _ _ _ q9 _ (HeckeWeil.Money.payLeaf 10000 10000 (Real.log R))
                                                         let q11 := Real.log q6
                                                         let q12 := Real.log (HeckeWeil.Money.NormLemma.qp 0 1 * q7)
                                                         let q13 := HeckeWeil.Money.scale 10000 q12
                                                         let q14 := q13 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                         let q15 := HeckeWeil.Money.scale 10000 q11 + q14
                                                         let q16 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 10000
                                                           (Real.log 1) + HeckeWeil.Money.scale 10000 (Real.log R⁻¹))
                                                         have q17 := HeckeWeil.Money.payRight _ _ _ q16 _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q10)
                                                         have q18 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log R⁻¹)
                                                         have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log 1)) _ q18
                                                         have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q19
                                                         let q21 := HeckeWeil.Money.scale 20000 (Real.log R) + q9
                                                         have q22 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q17) (HeckeWeil.Money.payLeft _ _ _ (q21 + q15) _ q20) (HeckeWeil.Money.flipEq _ _ (Real.log_inv R))
                                                         have q23 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log R)) _ (HeckeWeil.Money.payLeaf 0 10000 q8)
                                                         let q24 := HeckeWeil.Money.scale 20000 (Real.log R⁻¹)
                                                         let q25 := HeckeWeil.Money.scale 10000 (Real.log 1) + q24
                                                         let q26 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25
                                                         have q27 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q23)
                                                         let q28 := HeckeWeil.Money.scale 20000 (Real.log R) + HeckeWeil.Money.scale 0 q8
                                                         have q29 := HeckeWeil.Money.payRight _ _ _ q28 _ (@HeckeWeil.Money.payLeft 10000 _ _ q14 q11 (@HeckeWeil.Money.payLeaf 0 10000 q11))
                                                         have q30 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q26 _ q29)
                                                         have q31 := HeckeWeil.Money.payLe _ _ _ _ _ _ q27 q30 (@HeckeWeil.Money.weakenEq q8 _ (@Real.log_inv q6))
                                                         have q32 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeaf 0 10000 (Real.log 1))
                                                         have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q32
                                                         let q34 := HeckeWeil.Money.scale 0 q11
                                                         let q35 := q34 + q14
                                                         have q36 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ (q28 + q35) _ q33) (@HeckeWeil.Money.payZero 10000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                         have q37 := HeckeWeil.Money.payRight _ _ _ q28 _ (@HeckeWeil.Money.payRight 10000 _ q14 q34 _ (@HeckeWeil.Money.payRight 10000 _ _ q13 _ (@HeckeWeil.Money.payLeaf 0 10000 _)))
                                                         have q38 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0
                                                           (Real.log 1) + q24)) _ q37
                                                         have q39 := HeckeWeil.Money.payLeaf 69310000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q39
                                                         let q41 := q28 + (q34 + (q13 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))))
                                                         have q42 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q40)
                                                         have q43 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ q26 _ _ q33) (HeckeWeil.Money.payNeg _ _ _ _ q42)
                                                         have q44 := HeckeWeil.Money.payLe _ _ _ _ _ _ q38 q43 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 1))
                                                         have q45 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q22 q31) (HeckeWeil.Money.stepLL _ _ _ q36 q44)
                                                         have q46 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 10000 q12)
                                                         have q47 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payRight _ _ _ q34 _ q46)
                                                         let q48 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25
                                                         have q49 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                         let q50 := HeckeWeil.Money.scale 0 q12
                                                         have q51 := HeckeWeil.Money.payRight _ _ _ q34 _ (HeckeWeil.Money.payRight _ _ _ q50 _ q49)
                                                         have q52 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q51)
                                                         have q53 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q52 (@HeckeWeil.Money.payRight 10000 _ _ q48 q8 (@HeckeWeil.Money.payLeft 10000 q28 q21 _ q8 q23))
                                                         have q54 := HeckeWeil.Money.Translate.rdiv (1 / 2) (Nat.cast ⌈1 / R⌉₊)
                                                         have q55 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                         have q56 := HeckeWeil.Money.NormLemma.tr _ _ _ q55 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                                         have q57 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q56
                                                         have q58 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
                                                         have q59 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q57 q58)
                                                         have q60 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 R) (HeckeWeil.Money.NormLemma.ti1' (R⁻¹))
                                                         have q61 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q60)
                                                         have q62 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil (1 / R)) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q61)
                                                         have q63 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q62 (HeckeWeil.Money.NormLemma.rr 0)
                                                         have q64 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil (1 / R)) q63
                                                         have q65 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q59 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q64)
                                                         have q66 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q54 q65) (HeckeWeil.Money.NormLemma.rr R)
                                                         have q71 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 48045692 1)
                                                         let q72 := q21 + (q34 + (q50 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))))
                                                         have q73 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q71)
                                                         let q74 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25 + q72
                                                         have q75 := HeckeWeil.Money.payScale 6932 6931 q74 (q48 + q72) 1 q73
                                                         have q76 := HeckeWeil.Money.payLeaf 69310000 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q76
                                                         have q78 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q77)
                                                         let q79 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 138630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25 + q72
                                                         have q80 := HeckeWeil.Money.payScale 6932 10000 q74 q79 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q78
                                                         have q81 := HeckeWeil.Money.payLt _ _ _ _ _ _ q75 q80 HeckeWeil.Money.LogConst.lower
                                                         have q82 := HeckeWeil.Money.payLeaf 69320000 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q83 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q82
                                                         have q84 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q83)
                                                         let q85 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25 + q72
                                                         have q86 := HeckeWeil.Money.payScale 6931 10000 q85 q79 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q84
                                                         have q87 := HeckeWeil.Money.payScale 6931 6932 q85 (q26 + q72) 1 (@HeckeWeil.Money.payLeft 48045692 _ q26 q72 _ (@HeckeWeil.Money.payLeft 48045692 _ _ q25 _
                                                           (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1))))
                                                         have q88 := HeckeWeil.Money.payLt _ _ _ _ _ _ q86 q87 HeckeWeil.Money.LogConst.upper
                                                         let q89 := HeckeWeil.Money.scale 10000 (Real.log R) + q9
                                                         have q90 := HeckeWeil.Money.payRight _ _ _ q89 _ (@HeckeWeil.Money.payRight 10000 _ q14 q34 q12 (@HeckeWeil.Money.payLeft 10000 q50 q13 _ q12 (HeckeWeil.Money.payLeaf 0 10000 q12)))
                                                         have q92 := HeckeWeil.Money.payRight _ _ _ q89 _ (@HeckeWeil.Money.payLeft 10000 q34 _ q14 q11 (@HeckeWeil.Money.payLeaf 0 10000 q11))
                                                         have q93 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame R) hR
                                                         have q99 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q3) _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹))
                                                         let q100 := HeckeWeil.Money.scale 1 q4
                                                         let q101 := HeckeWeil.Money.scale 1 q6
                                                         let q102 := HeckeWeil.Money.scale 1 q5 + q101
                                                         let q103 := q100 + q102
                                                         have q104 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q99)
                                                         have q106 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                         let q107 := HeckeWeil.Money.scale 2 q4
                                                         let q108 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 0 q3
                                                         have q109 := HeckeWeil.Money.payRight 1 q103 (q107 + q102) q108 q4 q106
                                                         have q110 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                                         let q111 := HeckeWeil.Money.scale 2 q5 + q101
                                                         have q112 := HeckeWeil.Money.payRight 1 q102 q111 q107 q5 q110
                                                         have q114 := HeckeWeil.Money.payLeft _ _ _ q111 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                         let q115 := q100 + q111
                                                         have q116 := HeckeWeil.Money.payRight 1 q115 (q107 + q111) q108 q4 q114
                                                         have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 R⁻¹) _ (HeckeWeil.Money.payLeaf 0 1 q3)
                                                         have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ (HeckeWeil.Money.payLeaf 1 1 q6)
                                                         let q120 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 1 q3
                                                         have q121 := HeckeWeil.Money.payRight _ _ _ q120 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q119)
                                                         have q126 := fun (q94 : q3 = q3) (q95 : q5 = q5) (q96 : q4 ≤ q3) (q97 : q5 ≤ q6) => have q105 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q3
                                                           (@HeckeWeil.Money.payRight 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3))) q104 (HeckeWeil.Money.weakenEq _ _ q94) :); have q113 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payNeg _ _ _ _ q109) (HeckeWeil.Money.payRight _ _ _ q108 _ q112) (HeckeWeil.Money.flipEq _ _ q95) :); have q118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q116
                                                           (HeckeWeil.Money.payLeft _ _ _ q115 _ q117) q96 :); have q122 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q103 q115 _ q5
                                                           (@HeckeWeil.Money.payRight 1 q102 q111 q100 q5 q110)) q121 q97 :); have q125 := (fun (q98 : q6 < R⁻¹) => have q123 := (HeckeWeil.Money.stepLT _ _ _ q122
                                                           (@HeckeWeil.Money.payLt 0 _ _ _ q6 _ q121 (@HeckeWeil.Money.payLeft 1 q120 _ q103 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹)))) q98) :);
                                                           have q124 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q105 q113) (HeckeWeil.Money.stepLT _ _ _ q118 q123) :); (HeckeWeil.Money.crash _ q124 :) :);
                                                           (HeckeWeil.Money.refuteLt _ _ q125 :)
                                                         have q127 := HeckeWeil.Money.protectCut _ q126 (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.DB.floorA q3) (HeckeWeil.Money.DB.maxA q5 0)
                                                         have q128 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (R⁻¹)) _ _ _ (HeckeWeil.Money.Bridge.right q6) q93 q127
                                                         have q129 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 q16 q26 _ _ q20) (HeckeWeil.Money.payRight _ _ _ q16 _ q92) q128
                                                         have q133 := fun (q1 : ¬1 / 2 / Nat.cast d ≤ R) => have q67 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q66 q1) :); have q68 := (HeckeWeil.Money.stepTL _ _ _ hR
                                                           (HeckeWeil.Money.relax _ _ q67) :); have q69 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q68) :); have q70 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payRight _ _ _ q48 _ q47) q53 q69 :); have q91 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ q72 q26 _
                                                           (@HeckeWeil.Money.payLeft 10000 _ q21 _ _ q10)) (HeckeWeil.Money.payRight _ _ _ q26 _ q90) (@HeckeWeil.Money.DB.logPosLt R _ hR q67) :);
                                                           have q130 := (HeckeWeil.Money.stepTT _ _ _ q88 (HeckeWeil.Money.stepTL _ _ _ q91 q129) :); have q131 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q70 q81) q130 :);
                                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q45 q131) :)
                                                         exact byContradiction q133)), by rw [Grid.card]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                                           let q3 := -R⁻¹
                                                                                                           let q4 : ℝ := Int.cast ⌊q3⌋
                                                                                                           let q5 := -q4
                                                                                                           let q6 := max q5 0
                                                                                                           let q7 := Real.log q6
                                                                                                           let q8 := HeckeWeil.Money.scale 1 q7
                                                                                                           have q9 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log R))
                                                                                                           let q10 := Real.log R⁻¹
                                                                                                           have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q9
                                                                                                           have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ q11
                                                                                                           have q13 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q12) (@HeckeWeil.Money.payRight 1 _ _ _ q10
                                                                                                             (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10))) (HeckeWeil.Money.flipEq _ _ (Real.log_inv R))
                                                                                                           have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                                             (HeckeWeil.Money.payLeaf 0 2 (Real.log 1))
                                                                                                           let q15 := HeckeWeil.Money.scale 2 (Real.log R)
                                                                                                           let q16 := HeckeWeil.Money.scale 2 q10 + (q15 + q8)
                                                                                                           have q17 := HeckeWeil.Money.payZero 2 (HeckeWeil.Money.scale 1 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q16)
                                                                                                           have q18 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q16 _ q14) q17
                                                                                                             (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                                                                           have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q10) _ q9
                                                                                                           have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) _ q19
                                                                                                           have q21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                                             (HeckeWeil.Money.payLeaf 0 1 (Real.log 1))
                                                                                                           let q22 := HeckeWeil.Money.scale 1 (Real.log R) + q8
                                                                                                           have q23 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q10 + q22) _ q21
                                                                                                           have q24 := HeckeWeil.Money.payLe _ _ _ _ _ _ q20 q23 (HeckeWeil.Money.DB.logPosLe _ _ hR hR')
                                                                                                           let q25 := HeckeWeil.Money.scale 1 q10 + q22
                                                                                                           have q26 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q25) (HeckeWeil.Money.scale 1 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q25) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                             (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                                                                           have q27 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q26 (@HeckeWeil.Money.payRight 1 q25 _ _ q10 (@HeckeWeil.Money.payLeft 1 _ _ q22 q10
                                                                                                             (@HeckeWeil.Money.payLeaf 1 1 q10)))
                                                                                                           have q28 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log R)) _ (HeckeWeil.Money.payLeaf 1 1 q7)
                                                                                                           have q29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q28
                                                                                                           have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q29
                                                                                                           let q32 := R ^ 2
                                                                                                           let q33 := Real.log (HeckeWeil.Money.NormLemma.qp 3 0 * q32⁻¹)
                                                                                                           let q34 := q6 ^ 2
                                                                                                           let q35 := Real.log q34
                                                                                                           let q37 := Real.log q32⁻¹
                                                                                                           let q41 := Real.log q32
                                                                                                           let q44 := HeckeWeil.Money.scale 2 q7
                                                                                                           let q47 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q10
                                                                                                           let q48 := HeckeWeil.Money.scale 1 q35
                                                                                                           have q49 := HeckeWeil.Money.payLeft _ _ _ (q15 + q48) _ (HeckeWeil.Money.payLeaf 0 2 q10)
                                                                                                           have q50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q49
                                                                                                           let q51 := HeckeWeil.Money.scale 1 q41
                                                                                                           let q52 := HeckeWeil.Money.scale 1 q33
                                                                                                           let q53 := q52 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                                           let q54 := HeckeWeil.Money.scale 1 q37 + q53
                                                                                                           let q55 := q44 + q51 + q54
                                                                                                           have q56 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payLeaf 0 2 (Real.log R))
                                                                                                           let q57 := HeckeWeil.Money.scale 0 q10
                                                                                                           have q58 := HeckeWeil.Money.payRight 2 (HeckeWeil.Money.scale 0 (Real.log R) + q48) (q15 + q48) q57 (Real.log R) q56
                                                                                                           have q59 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q58
                                                                                                           have q60 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q59)
                                                                                                           have q62 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log R)) _ (HeckeWeil.Money.payLeaf 0 1 q35)
                                                                                                           have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q57 _ q62)
                                                                                                           have q64 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payLeaf 2 2 q7)
                                                                                                           let q65 := HeckeWeil.Money.scale 0 q35
                                                                                                           let q66 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1
                                                                                                             (Real.log 1) + (q57 + (HeckeWeil.Money.scale 0 (Real.log R) + q65))
                                                                                                           have q67 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q54 _ q64)
                                                                                                           let q68 := HeckeWeil.Money.scale 4 q7
                                                                                                           let q69 := q68 + q51
                                                                                                           let q70 := q69 + q54
                                                                                                           have q71 := HeckeWeil.Money.payScale 1 2 (q66 + q55) (q66 + q70) q7 q67
                                                                                                           have q73 := HeckeWeil.Money.payRight _ _ _ q66 _ (@HeckeWeil.Money.payLeft 1 _ q69 q54 q41 (@HeckeWeil.Money.payRight 1 _ q51 q68 q41
                                                                                                             (@HeckeWeil.Money.payLeaf 0 1 q41)))
                                                                                                           have q74 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payLeaf 0 2 (Real.log R))
                                                                                                           have q75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q57 _ q74)
                                                                                                           let q76 := q68 + HeckeWeil.Money.scale 0 q41 + q54
                                                                                                           let q77 := q57 + (q15 + q65)
                                                                                                           let q78 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q77
                                                                                                           have q79 := HeckeWeil.Money.payScale 1 2 (q66 + q76) (q78 + q76) (Real.log R) (HeckeWeil.Money.payLeft _ _ _ q76 _ q75)
                                                                                                           have q81 := HeckeWeil.Money.payRight _ _ _ q78 _ (@HeckeWeil.Money.payLeft 1 _ q69 q54 q41 (@HeckeWeil.Money.payRight 1 _ q51 q68 q41
                                                                                                             (@HeckeWeil.Money.payLeaf 0 1 q41)))
                                                                                                           have q82 := HeckeWeil.Money.payRight _ _ _ q78 _ (@HeckeWeil.Money.payRight 1 q54 _ q69 q37 (@HeckeWeil.Money.payLeft 1 _ _ q53 q37
                                                                                                             (@HeckeWeil.Money.payLeaf 1 1 q37)))
                                                                                                           have q85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                                                             (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                                                                                                           let q86 := q69 + (HeckeWeil.Money.scale 2 q37 + q53)
                                                                                                           have q87 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q85)
                                                                                                           have q89 := HeckeWeil.Money.payLeaf 0 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                                                           have q90 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ q89
                                                                                                           have q91 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q90)
                                                                                                           let q92 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q77
                                                                                                           have q93 := HeckeWeil.Money.payScale 1 2 (q92 + q86) (q78 + q86) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q91
                                                                                                           have q94 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                                                           have q95 := HeckeWeil.Money.payRight 1 q53 (q52 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                                                                             (HeckeWeil.Money.scale 2 q37) (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (HeckeWeil.Money.payRight _ _ _ q52 _ q94)
                                                                                                           have q96 := HeckeWeil.Money.payRight _ _ _ q92 _ (HeckeWeil.Money.payRight _ _ _ q69 _ q95)
                                                                                                           have q98 := HeckeWeil.Money.payLeft _ _ _ (q52 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                                                                                                             (HeckeWeil.Money.payLeaf 1 1 q37)
                                                                                                           have q99 := HeckeWeil.Money.payRight _ _ _ q92 _ (HeckeWeil.Money.payRight _ _ _ q69 _ q98)
                                                                                                           have q100 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q70 _ q92 _ (@HeckeWeil.Money.payRight 1 q54 _ q69 _
                                                                                                             (@HeckeWeil.Money.payRight 1 q53 _ _ _ (HeckeWeil.Money.payRight _ _ _ q52 _ q94)))) q99
                                                                                                           have q101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                                                                                                             (HeckeWeil.Money.payLeaf 1 1 q33)
                                                                                                           have q102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q37) _ q101
                                                                                                           have q103 := HeckeWeil.Money.payRight _ _ _ q92 _ (HeckeWeil.Money.payRight _ _ _ q69 _ q102)
                                                                                                           have q105 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payLeaf 0 1 q35)
                                                                                                           have q106 := HeckeWeil.Money.payRight 1 (q15 + q65) (q15 + q48) q57 q35 q105
                                                                                                           have q107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q106
                                                                                                           have q109 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2 1 _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ q55 _
                                                                                                             (@HeckeWeil.Money.payLeft 2 _ _ _ _ q90))) (HeckeWeil.Money.payLeft _ _ _ q55 _ q50)
                                                                                                           have q115 := fun (q31 : q33 < q35) (q36 : q33 = Real.log (HeckeWeil.Money.NormLemma.qp 3 0) + q37) (q38 : Real.log
                                                                                                             (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
                                                                                                             (q39 : Real.log 1 = 0) (q40 : q37 = -q41) (q42 : q41 = q15) (q43 : q35 = q44) (q45 : q10 = -Real.log R) =>
                                                                                                             have q61 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q50) q60 (HeckeWeil.Money.weakenEq _ _ q45) :);
                                                                                                             have q72 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q63) q71 (HeckeWeil.Money.weakenEq _ _ q43) :);
                                                                                                             have q80 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q73 q79 (HeckeWeil.Money.weakenEq _ _ q42) :);
                                                                                                             have q83 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q81) q82 (HeckeWeil.Money.flipEq _ _ q40) :);
                                                                                                             have q84 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q61 q72) (HeckeWeil.Money.stepLL _ _ _ q80 q83) :);
                                                                                                             have q88 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) q87 (HeckeWeil.Money.flipEq _ _ q39) :);
                                                                                                             have q97 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q93 q87) q96
                                                                                                             (@HeckeWeil.Money.flipEq _ _ q38) :); have q104 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q100 q103
                                                                                                             (@HeckeWeil.Money.flipEq q33 _ q36) :); have q108 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q103
                                                                                                             (HeckeWeil.Money.payLeft _ _ _ q70 _ q107) q31 :); have q114 := (fun (q46 : q7 ≤ q47) =>
                                                                                                             have q110 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 q55 q70 _ q7
                                                                                                             (HeckeWeil.Money.payLeft _ _ _ q54 _ q64)) q109 q46 :); have q111 := (HeckeWeil.Money.stepLT _ _ _ q104
                                                                                                             (HeckeWeil.Money.stepTL _ _ _ q108 q110) :); have q112 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                             (HeckeWeil.Money.stepLL _ _ _ q88 q97) q111 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q84 q112) :) :);
                                                                                                             (HeckeWeil.Money.refuteLe _ _ q114 :)
                                                                                                           have q116 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q32) (HeckeWeil.Money.DB.evenPos _ 2 hR)
                                                                                                           have q117 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 (q32⁻¹)) q116
                                                                                                           let q118 := 1 / R
                                                                                                           have q119 := HeckeWeil.Money.Translate.rpowN (Nat.cast ⌈q118⌉₊) 2
                                                                                                           have q120 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 R) (HeckeWeil.Money.NormLemma.ti1' (R⁻¹))
                                                                                                           have q121 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q120)
                                                                                                           have q122 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil q118)
                                                                                                             (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q121)
                                                                                                           have q123 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q122 (HeckeWeil.Money.NormLemma.rr 0)
                                                                                                           have q124 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil q118) q123
                                                                                                           have q125 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q124 (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                                                           have q126 := HeckeWeil.Money.NormLemma.tr _ _ _ q125 (HeckeWeil.Money.NormLemma.rpnat q6 1)
                                                                                                           have q127 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow ⌈q118⌉₊ 2)
                                                                                                             (HeckeWeil.Money.NormLemma.tr _ _ _ q119 q126)
                                                                                                           have q128 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr R) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                                                           have q129 := HeckeWeil.Money.NormLemma.tr _ _ _ q128 (HeckeWeil.Money.NormLemma.rpnat R 1)
                                                                                                           have q130 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN R 2) q129
                                                                                                           have q131 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                                                                             (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q130)
                                                                                                           have q132 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 4 (R ^ 2)) q131
                                                                                                           have q136 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right 1) 1
                                                                                                           have q142 := fun (q137 : 0 < q34) (q138 : 0 ≤ q6) => have q141 := (fun (q139 : q6 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                                                             (HeckeWeil.Money.DB.powZero _ 1 q138 q139) q137 :); (HeckeWeil.Money.refuteLe _ _ q141 :)
                                                                                                           have q143 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q32) (HeckeWeil.Money.DB.evenNN R 1)
                                                                                                           have q144 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 3 0 (q32⁻¹)) q143
                                                                                                           have q153 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q3) _ (HeckeWeil.Money.payLeaf 2 2 (R⁻¹))
                                                                                                           have q154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ q153
                                                                                                           let q155 := HeckeWeil.Money.scale 2 q4
                                                                                                           let q156 := HeckeWeil.Money.scale 2 q5
                                                                                                           let q157 := HeckeWeil.Money.scale 2 q6
                                                                                                           let q158 := q155 + (q156 + q157)
                                                                                                           have q159 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q154)
                                                                                                           have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 R⁻¹) _ (HeckeWeil.Money.payLeaf 2 2 q3)
                                                                                                           have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ q160
                                                                                                           have q163 := HeckeWeil.Money.payLeft _ _ _ q157 _ (HeckeWeil.Money.payLeaf 0 2 q5)
                                                                                                           have q164 := HeckeWeil.Money.payRight 2 (HeckeWeil.Money.scale 0 q5 + q157) (q156 + q157) q155 q5 q163
                                                                                                           let q165 := HeckeWeil.Money.scale 2 1 + (HeckeWeil.Money.scale 4 R⁻¹ + HeckeWeil.Money.scale 4 q3)
                                                                                                           have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q5 + q157) _ (HeckeWeil.Money.payLeaf 0 2 q4)
                                                                                                           have q167 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q165 _ q166)
                                                                                                           have q169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q5) _ (HeckeWeil.Money.payLeaf 0 2 q6)
                                                                                                           have q170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4) _ q169
                                                                                                           let q173 := q156 + HeckeWeil.Money.scale 0 q6
                                                                                                           have q174 := HeckeWeil.Money.payLeft _ _ _ q173 _ (HeckeWeil.Money.payLeaf 0 2 q4)
                                                                                                           let q175 := HeckeWeil.Money.scale 4 R⁻¹ + HeckeWeil.Money.scale 2 q3
                                                                                                           have q176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + q175) _ q174
                                                                                                           have q177 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payLeaf 2 2 1)
                                                                                                           let q178 := q155 + q173
                                                                                                           have q179 := HeckeWeil.Money.payLeft 2 (HeckeWeil.Money.scale 2 1 + q175) (HeckeWeil.Money.scale 4 1 + q175) q178 1 q177
                                                                                                           let q181 := HeckeWeil.Money.scale 2 R⁻¹ + HeckeWeil.Money.scale 2 q3
                                                                                                           let q182 := HeckeWeil.Money.scale 4 1 + q181
                                                                                                           have q183 := HeckeWeil.Money.payRight _ _ _ q182 _ (@HeckeWeil.Money.payRight 1 q173 _ q155 q6
                                                                                                             (@HeckeWeil.Money.payRight 1 _ _ q156 q6 (@HeckeWeil.Money.payLeaf 0 1 q6)))
                                                                                                           let q185 := HeckeWeil.Money.scale 2 1 + q181
                                                                                                           have q186 := HeckeWeil.Money.payRight _ _ _ q185 _ (@HeckeWeil.Money.payRight 1 _ _ q155 q6
                                                                                                             (@HeckeWeil.Money.payRight 1 _ q157 q156 q6 (@HeckeWeil.Money.payLeaf 1 1 q6)))
                                                                                                           have q191 := fun (q147 : q3 = q3) (q148 : q5 = q5) (q149 : q6 = q5) (q150 : q3 < q4 + 1) (q151 : HeckeWeil.Money.scale 2 R⁻¹ < q6) =>
                                                                                                             have q162 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q159 (HeckeWeil.Money.payLeft _ _ _ q158 _ q161)
                                                                                                             (HeckeWeil.Money.flipEq _ _ q147) :); have q168 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                                                             (HeckeWeil.Money.payRight _ _ _ q165 _ q164) q167 (HeckeWeil.Money.weakenEq _ _ q148) :);
                                                                                                             have q171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q165 _ q170)
                                                                                                             (@HeckeWeil.Money.payRight 2 _ _ q165 q5 (@HeckeWeil.Money.payRight 2 _ _ _ q5 (@HeckeWeil.Money.payLeft 2 _ q156 _ q5
                                                                                                             (HeckeWeil.Money.payLeaf 0 2 q5)))) (HeckeWeil.Money.weakenEq _ _ q149) :); have q172 := (HeckeWeil.Money.stepLL _ _ _ q162
                                                                                                             (HeckeWeil.Money.stepLL _ _ _ q168 q171) :); have q180 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                                                             (@HeckeWeil.Money.payLeft 2 _ q165 _ q3 q161) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q176 q179) q150 :);
                                                                                                             have q184 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ q178 _
                                                                                                             (@HeckeWeil.Money.payRight 2 _ q175 _ _ q153))) q183 q151 :); have q190 := (fun (q152 : HeckeWeil.Money.scale 2 1 < q6) =>
                                                                                                             have q187 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ _ (@HeckeWeil.Money.payLeft 2 _ q182 _ _
                                                                                                             (@HeckeWeil.Money.payLeft 2 _ _ q181 _ (HeckeWeil.Money.payLeaf 2 2 1)))) q186 q152 :);
                                                                                                             have q188 := (HeckeWeil.Money.stepTT _ _ _ q180 (HeckeWeil.Money.stepTT _ _ _ q184 q187) :); (HeckeWeil.Money.crash _
                                                                                                             (HeckeWeil.Money.stepLT _ _ _ q172 q188) :) :); (HeckeWeil.Money.refuteLt _ _ q190 :)
                                                                                                           have q197 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q3) _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹))
                                                                                                           let q198 := HeckeWeil.Money.scale 1 q4
                                                                                                           let q199 := q198 + HeckeWeil.Money.scale 1 q5
                                                                                                           have q200 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q199 _ q197)
                                                                                                           have q202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q5) _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                                                                           let q203 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 0 q3
                                                                                                           have q204 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q203 _ q202)
                                                                                                           have q206 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                                                                                           have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 R⁻¹) _ (HeckeWeil.Money.payLeaf 0 1 q3)
                                                                                                           have q208 := HeckeWeil.Money.payLeft _ _ _ (q198 + q156) _ q207
                                                                                                           have q210 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                                                                                           let q211 := HeckeWeil.Money.scale 1 R⁻¹ + HeckeWeil.Money.scale 1 q3
                                                                                                           have q216 := fun (q192 : q3 = q3) (q193 : q5 = q5) (q194 : q4 ≤ q3) (q195 : 0 < R⁻¹) =>
                                                                                                             have q201 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payRight 1 _ _ _ q3
                                                                                                             (@HeckeWeil.Money.payLeaf 0 1 q3))) q200 (HeckeWeil.Money.weakenEq _ _ q192) :);
                                                                                                             have q205 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q204 (@HeckeWeil.Money.payRight 1 _ _ q203 q5
                                                                                                             (@HeckeWeil.Money.payRight 1 _ q156 q155 q5 (@HeckeWeil.Money.payLeaf 1 1 q5))) (HeckeWeil.Money.flipEq _ _ q193) :);
                                                                                                             have q209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q203 _ q206) q208 q194 :); have q215 := (fun
                                                                                                             (q196 : q5 < 0) => have q212 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q211 _ q210)
                                                                                                             (HeckeWeil.Money.payZero 1 (q211 + q199)) q196 :); have q213 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ _
                                                                                                             (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1
                                                                                                             (R⁻¹)))) q195) q212 :); have q214 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q201 q205)
                                                                                                             (HeckeWeil.Money.stepLT _ _ _ q209 q213) :); (HeckeWeil.Money.crash _ q214 :) :); (HeckeWeil.Money.refuteLt _ _ q215 :)
                                                                                                           have q217 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame R) hR
                                                                                                           have q218 := HeckeWeil.Money.protectCut _ q216 (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q5)
                                                                                                             (HeckeWeil.Money.DB.floorA q3) q217
                                                                                                           have q224 := fun (q219 : q47 < q7) (q220 : 0 < q6) => have q223 := (fun (q221 : q6 ≤ HeckeWeil.Money.scale 2 R⁻¹) =>
                                                                                                             HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q6 q7 (HeckeWeil.Money.Bridge.right q6) _ _ q47
                                                                                                             (@HeckeWeil.Money.Bridge.dyadic _ _ q10 (@HeckeWeil.Money.Bridge.right _) 1) q220 q221) q219 :);
                                                                                                             (HeckeWeil.Money.refuteLe _ _ q223 :)
                                                                                                           have q230 := fun (q1 : ¬Nat.cast (d ^ 2) ≤ 4 / R ^ 2) => have q133 := (HeckeWeil.Money.Translate.no _ _
                                                                                                             (HeckeWeil.Money.Translate.r_le _ _ _ _ q127 q132) q1 :); have q134 := (HeckeWeil.Money.DB.logPosLt _ _ q117
                                                                                                             (HeckeWeil.Money.refuteLe _ _ q133) :); have q135 := (HeckeWeil.Money.protectCut _ q115 q134 (HeckeWeil.Money.DB.mulLogP _ _ q117)
                                                                                                             (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) Real.log_one (Real.log_inv q32) (HeckeWeil.Money.DB.powLog R 2)
                                                                                                             (HeckeWeil.Money.DB.powLog q6 2) (Real.log_inv R) :); have q145 := (HeckeWeil.Money.stepLT _ _ _ q144
                                                                                                             (HeckeWeil.Money.refuteLe _ _ q133) :); have q146 := (HeckeWeil.Money.protectCut _ q142 q145 (HeckeWeil.Money.DB.maxB q5 0) :);
                                                                                                             have q225 := (HeckeWeil.Money.protectCut _ q191 (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q5)
                                                                                                             (HeckeWeil.Money.DB.maxL _ _ q218) (HeckeWeil.Money.DB.floorB q3) (HeckeWeil.Money.protectCut _ q224 q135 q146) :);
                                                                                                             have q226 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q6) _
                                                                                                             (HeckeWeil.Money.scale 2 1) _ q136 q146 q225 :); have q227 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q30
                                                                                                             (@HeckeWeil.Money.payPlus 1 _ _ _ _ _ q26 (@HeckeWeil.Money.payLeft 1 _ _ q25 _ (@HeckeWeil.Money.payRight 1 _ _ _ _
                                                                                                             (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))))) q226 :); have q228 := (HeckeWeil.Money.stepTL _ _ _
                                                                                                             (HeckeWeil.Money.payLt _ _ _ _ _ _ q27 q30 q135) q227 :); have q229 := (HeckeWeil.Money.stepLT _ _ _
                                                                                                             (HeckeWeil.Money.stepLL _ _ _ q13 q18) (HeckeWeil.Money.stepLT _ _ _ q24 q228) :); (HeckeWeil.Money.crash _ q229 :)
                                                                                                           exact byContradiction q230)⟩

/-- Select a relation with small exceptional set by double counting. -/
private lemma by_rows {m : ℕ} [NeZero m] (p : ι → Fin m → Prop)
    (h : ∀ i, #{j | p i j} ≤ 64) :
    ∃ j, #{i | p i j} * m ≤ Fintype.card ι * 64 := by
  by_contra! h'
  have : (∑ _j : Fin m, Fintype.card ι * 64) <
      (∑ j, #{i | p i j} * m) := sum_lt_sum_of_nonempty univ_nonempty (fun _ _ => h' _)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul] at this
  rw [mul_comm, mul_lt_mul_iff_left₀ (NeZero.pos m)] at this
  simp only [card_filter] at this
  rw [sum_comm] at this
  exact not_le.mpr this (by
    simpa only [card_filter, sum_const, card_univ, smul_eq_mul]
      using sum_le_sum (s := univ) (fun i _ => h i))

private def flagged (n : ℕ) (P : Pt) (r b : ℝ) :=
  ∃ t : Grid (8*n), |dist P t.val - r| ≤ b

set_option maxHeartbeats 4000000 in
private lemma few {n m : ℕ} [NeZero n]
    (P : Pt) (r : Fin m → ℝ) (b : ℝ)
    (hr : ∀ j, r j + b ≤ 1 / (4*n))
    (hg : ∀ i j, |r i - r j| ≤ 2*b → i = j) :
    #{j | flagged n P (r j) b} ≤ 64 := by
  let s : Finset (Fin m) := {j | flagged n P (r j) b}
  have (j : s) := (mem_filter.mp j.property).2
  unfold flagged at this
  choose t ht using this
  let f (j : s) : Grid 8 := ⟨n • (t j).val,
    mem_grid.mpr (by rw [← mul_smul]; exact (t j).val_killed)⟩
  (suffices q0 : Function.Injective f → #{j | flagged n P (r j) b} ≤ 64 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q9 := HeckeWeil.Money.NormLemma.qp 1 0 * b
      let q10 := HeckeWeil.Money.scale 1 q9
      have q11 := HeckeWeil.Money.payLeft _ _ _ q10 _ (HeckeWeil.Money.payLeaf 0 2 b)
      let q39 := HeckeWeil.Money.scale 0 b
      let q40 := q39 + q10
      let q45 := q39 + HeckeWeil.Money.scale 2 q9
      have q48 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 1 0 b)
      have q149 := HeckeWeil.Money.payRight _ _ _ q39 _ (HeckeWeil.Money.payLeaf 1 1 q9)
      have q156 := HeckeWeil.Money.payLeft _ _ _ q10 _ (HeckeWeil.Money.payLeaf 0 1 b)
      let q162 := HeckeWeil.Money.scale 1 b + q10
      have q178 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr b)
      let q201 := HeckeWeil.Money.NormLemma.qp 3 0 * Nat.cast n
      let q202 := q201⁻¹
      have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 0 10000 (Real.log q202))
      let q204 := Real.log q201
      have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q204) _ q203
      let q208 := HeckeWeil.Money.scale 10000 (Real.log (Nat.cast n))
      let q216 := HeckeWeil.Money.scale 0 (Real.log q202)
      let q217 := HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q216
      have q218 := HeckeWeil.Money.payLeft _ _ _ q217 _ (HeckeWeil.Money.payLeaf 0 10000 q204)
      let q223 := HeckeWeil.Money.scale 0 q204
      have q226 := HeckeWeil.Money.payLeaf 69310000 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q226
      have q235 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
      have q236 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payLeft _ _ _ q216 _ q235)
      let q241 := q223 + (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q216)
      have q248 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (Nat.cast n))
      have q266 := HeckeWeil.Money.Translate.n_lt _ _ _ _ HeckeWeil.Money.Translate.nzero (HeckeWeil.Money.NormLemma.rr (Nat.cast n))
      have q267 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
      have q268 := HeckeWeil.Money.Translate.yes _ _ q266 (@NeZero.pos _ _ _ q267 _ qi1)
      have q269 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 (Nat.cast n)) q268
      have q270 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q269)
      have q272 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 48045692 1)
      let q274 := HeckeWeil.Money.scale 10000 q204 + q217
      have q279 := HeckeWeil.Money.payLeaf 69310000 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q279
      have q285 := HeckeWeil.Money.payLeaf 69320000 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q285
      have q296 := HeckeWeil.Money.payLeaf 69320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q296
      have q308 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast n))
      let q316 := HeckeWeil.Money.scale 2 q202
      let q332 := HeckeWeil.Money.scale 1 q202
      have q341 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q342 := HeckeWeil.Money.Translate.rdiv 1 (4 * Nat.cast n)
      have q343 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) (HeckeWeil.Money.NormLemma.rr (Nat.cast n))
      have q344 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q343)
      have q345 := HeckeWeil.Money.NormLemma.tr _ _ _ q344 (HeckeWeil.Money.NormLemma.ti1' q202)
      let q379 := HeckeWeil.Money.scale 0 q202
      have q449 := fun ⦃q1 : ↥s⦄ ⦃q2 : ↥s⦄ (q3 : f q1 = f q2) => let q4 := ((t q1).val :); let q5 := ((t q2).val :); let q12 := (r q1.val :); let q13 := (r q2.val :); let q14 := (-q13 :); let q15 := (q12 + q14 :); let q16 := (|q15| :);
        let q17 := (HeckeWeil.Money.scale 1 q16 :); let q18 := (HeckeWeil.Money.scale 1 q12 :); let q19 := (HeckeWeil.Money.scale 1 q14 :); let q20 := (HeckeWeil.Money.scale 1 q15 :); let q21 := (q18 + (q19 + q20) :);
        have q22 := (HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payRight _ _ _ q17 _ q11) :); let q23 := (dist P q5 :); let q24 := (HeckeWeil.Money.scale 1 q23 :); let q25 := (-q12 :); let q26 := (HeckeWeil.Money.scale 1 q25 :);
        let q27 := (q23 + q25 :); let q28 := (HeckeWeil.Money.scale 1 q27 :); let q29 := (q24 + (q26 + q28) :); let q30 := (|q27| :); let q31 := (HeckeWeil.Money.scale 1 q30 :); let q32 := (q23 + q14 :);
        let q33 := (HeckeWeil.Money.scale 1 q32 :); let q34 := (|q32| :); let q35 := (HeckeWeil.Money.scale 1 q34 :); let q36 := (q33 + q35 :); let q37 := (q31 + q36 :); let q38 := (q29 + q37 :); let q41 := (q21 + (q17 + q40) + q38 :);
        let q42 := (q17 + (HeckeWeil.Money.scale 2 b + q10) :); have q43 := (HeckeWeil.Money.payScale 1 2 q41 (q21 + q42 + q38) b (HeckeWeil.Money.payLeft _ _ _ q38 _ q22) :); have q44 := (HeckeWeil.Money.payRight _ _ _ q21 _
        (@HeckeWeil.Money.payRight 1 q40 _ q17 q9 (@HeckeWeil.Money.payRight 1 q10 _ q39 q9 (@HeckeWeil.Money.payLeaf 1 1 q9))) :); let q46 := (q17 + q45 :); have q47 := (HeckeWeil.Money.payScale 1 1 q41 (q21 + q46 + q38) q9
        (HeckeWeil.Money.payLeft _ _ _ q38 _ q44) :); let q49 := (HeckeWeil.Money.scale 0 q14 :); have q50 := (HeckeWeil.Money.payLeft _ _ _ (q49 + q20) _ (HeckeWeil.Money.payLeaf 0 1 q12) :);
        have q51 := (HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q50) :); have q52 := (HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payLeaf 0 1 q14) :); have q53 := (HeckeWeil.Money.payRight 1
        (q49 + q20) (q19 + q20) q18 q14 q52 :); have q54 := (HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q53) :); have q55 := (HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeaf 1 1 q15) :);
        have q56 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q12) _ q55 :); have q57 := (HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q56) :); have q58 := (HeckeWeil.Money.flipEq _ _
        (HeckeWeil.Money.NormLemma.rr q15) :); have q59 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q51 q54) q57 q58 :); have q60 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q47 q48) q59 :); let q61 := (HeckeWeil.Money.scale 2 q15 :); let q62 := (q49 + q61 :); have q63 := (HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payLeaf 0 1 q12) :);
        have q64 := (HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q63) :); have q65 := (HeckeWeil.Money.payLeft _ _ _ q37 _ (@HeckeWeil.Money.payRight 1 _ _ q24 q25 (@HeckeWeil.Money.payLeft 1 q26 _ q28 q25
        (@HeckeWeil.Money.payLeaf 1 1 q25))) :); let q66 := (q18 + q62 + q46 :); have q67 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q25) :); have q68 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payNeg _ _ _ _ q64) (HeckeWeil.Money.payRight _ _ _ q66 _ q65) q67 :); have q69 := (HeckeWeil.Money.payRight _ _ _ q66 _ (@HeckeWeil.Money.payLeft 1 _ q29 q37 q23 (@HeckeWeil.Money.payLeft 1 _ q24 _ q23
        (@HeckeWeil.Money.payLeaf 0 1 q23))) :); have q70 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q69 (HeckeWeil.Money.payRight _ _ _ q66 _ q65) :); let q71 := (HeckeWeil.Money.scale 0 q23 :);
        have q72 := (HeckeWeil.Money.payRight _ _ _ q71 _ (@HeckeWeil.Money.payRight 1 q28 _ q26 q27 (@HeckeWeil.Money.payLeaf 1 1 q27)) :); have q73 := (HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q72) :);
        have q74 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q27) :); let q75 := (q26 + HeckeWeil.Money.scale 2 q27 :); have q76 := (HeckeWeil.Money.payRight _ _ _ (q71 + q75) _ (@HeckeWeil.Money.payRight 1 _ q36 q31 q32
        (@HeckeWeil.Money.payLeft 1 _ q33 q35 q32 (@HeckeWeil.Money.payLeaf 0 1 q32))) :); have q77 := (HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payLeaf 0 1 q23) :); let q78 := (q31 + (HeckeWeil.Money.scale 0 q32 + q35) :);
        have q79 := (HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q77) :); have q80 := (HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeaf 0 1 q14) :); have q81 := (HeckeWeil.Money.payRight 1 q62
        (q19 + q61) q18 q14 q80 :); let q82 := (q24 + q75 + q78 :); have q83 := (HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q81) :); have q84 := (HeckeWeil.Money.weakenEq _ _
        (HeckeWeil.Money.NormLemma.rr q32) :); have q85 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q66 _ q76) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q79 q83) q84 :); have q86 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.payLe _ _ _ _ _ _ q70 q73 q74) q85 :); have q87 := (HeckeWeil.Money.stepLL _ _ _ q60 (HeckeWeil.Money.stepLL _ _ _ q68 q86) :); have q88 := (HeckeWeil.Money.payRight _ _ _ (q18 + (q19 + q61)) _
        (@HeckeWeil.Money.payLeft 1 _ q17 q45 q16 (@HeckeWeil.Money.payLeaf 0 1 q16)) :); let q89 := (HeckeWeil.Money.scale 0 q16 + q45 :); have q90 := (HeckeWeil.Money.payLeft _ _ _ q89 _ (@HeckeWeil.Money.payRight 1 _ _ q18 q15
        (@HeckeWeil.Money.payRight 1 q20 q61 q19 q15 (HeckeWeil.Money.payLeaf 1 1 q15))) :); have q91 := (HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q82 _ q90) :); have q103 := (HeckeWeil.Money.payLeft _ _ _ q46 _
        (@HeckeWeil.Money.payRight 1 _ _ q18 q15 (@HeckeWeil.Money.payRight 1 _ q20 q19 q15 (@HeckeWeil.Money.payLeaf 0 1 q15))) :); let q104 := (HeckeWeil.Money.scale 0 q15 :); let q105 := (q19 + q104 :);
        have q106 := (HeckeWeil.Money.payLeft _ _ _ q105 _ (HeckeWeil.Money.payLeaf 1 1 q12) :); have q107 := (HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q106) :);
        have q108 := (HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payLeaf 1 1 q14) :); have q109 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q12) _ q108 :); have q110 := (HeckeWeil.Money.payLeft _ _ _ q38 _
        (HeckeWeil.Money.payLeft _ _ _ q46 _ q109) :); have q113 := (HeckeWeil.Money.payLeft _ _ _ q37 _ (@HeckeWeil.Money.payRight 1 _ _ q24 q25 (@HeckeWeil.Money.payLeft 1 _ q26 q28 q25 (@HeckeWeil.Money.payLeaf 0 1 q25))) :);
        let q114 := (HeckeWeil.Money.scale 2 q14 + q104 :); have q115 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q12 + q114 + q46) _ q113 :); let q116 := (HeckeWeil.Money.scale 0 q25 :);
        have q117 := (HeckeWeil.Money.payLeft _ _ _ (q24 + (q116 + q28) + q37) _ (@HeckeWeil.Money.payLeft 1 _ _ q46 q12 (@HeckeWeil.Money.payLeft 1 q18 _ q114 q12 (HeckeWeil.Money.payLeaf 1 1 q12))) :);
        have q119 := (HeckeWeil.Money.payRight _ _ _ q116 _ (HeckeWeil.Money.payLeaf 0 1 q27) :); have q120 := (HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q119) :); let q121 := (q18 + q114 + q46 :);
        let q122 := (HeckeWeil.Money.scale 0 q27 :); have q123 := (HeckeWeil.Money.payLeft _ _ _ (q116 + q122) _ (HeckeWeil.Money.payLeaf 1 1 q23) :); have q124 := (HeckeWeil.Money.payRight _ _ _ q121 _
        (HeckeWeil.Money.payLeft _ _ _ q37 _ q123) :); have q125 := (HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeaf 0 1 q25) :); let q126 := (q26 + q122 :); have q127 := (HeckeWeil.Money.payRight 1 (q116 + q122) q126
        (HeckeWeil.Money.scale 2 q23) q25 q125 :); have q128 := (HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q127) :); have q130 := (HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payLeaf 1 1 q23) :);
        have q131 := (HeckeWeil.Money.payLeft 1 (q24 + q126) (HeckeWeil.Money.scale 2 q23 + q126) q37 q23 q130 :); let q132 := (q18 + q105 :); let q133 := (q132 + q46 :); have q134 := (HeckeWeil.Money.payLeft _ _ _
        (HeckeWeil.Money.scale 2 q23 + q126 + q37) _ (@HeckeWeil.Money.payLeft 1 q132 _ q46 q14 (@HeckeWeil.Money.payRight 1 q105 q114 q18 q14 q108)) :); have q135 := (HeckeWeil.Money.payPlus _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q133 _ q131) q134 :); have q136 := (HeckeWeil.Money.payRight _ _ _ (q24 + q126) _ (@HeckeWeil.Money.payRight 1 q36 _ q31 q32 (@HeckeWeil.Money.payLeft 1 q33 _ q35 q32
        (@HeckeWeil.Money.payLeaf 1 1 q32))) :); let q139 := (HeckeWeil.Money.scale 2 q32 + q35 :); have q140 := (HeckeWeil.Money.payLeft _ _ _ (q31 + q139) _ (@HeckeWeil.Money.payRight 1 q126 _ q24 q27
        (@HeckeWeil.Money.payRight 1 q122 q28 q26 q27 (HeckeWeil.Money.payLeaf 0 1 q27))) :); have q141 := (HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q133 _ q140) :); have q142 := (HeckeWeil.Money.payLeft _ _ _ q139 _
        (HeckeWeil.Money.payLeaf 1 1 q30) :); have q143 := (HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payRight _ _ _ q29 _ q142) :); let q144 := (HeckeWeil.Money.scale 2 q30 :);
        have q145 := (HeckeWeil.Money.payRight _ _ _ q144 _ (@HeckeWeil.Money.payLeft 1 q33 _ q35 q32 (@HeckeWeil.Money.payLeaf 1 1 q32)) :); have q146 := (HeckeWeil.Money.payRight _ _ _ q133 _
        (HeckeWeil.Money.payRight _ _ _ q29 _ q145) :); have q147 := (HeckeWeil.Money.payRight _ _ _ q29 _ (@HeckeWeil.Money.payRight 1 q36 _ q144 q34 (@HeckeWeil.Money.payRight 1 q35 _ q33 q34 (@HeckeWeil.Money.payLeaf 1 1 q34))) :);
        have q150 := (HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q17 _ q149) :); let q151 := (q33 + HeckeWeil.Money.scale 2 q34 :); let q152 := (q29 + (q144 + q151) :);
        have q153 := (HeckeWeil.Money.payLeft _ _ _ q152 _ (@HeckeWeil.Money.payRight 1 _ _ q132 q16 (@HeckeWeil.Money.payLeft 1 q17 _ q40 q16 (@HeckeWeil.Money.payLeaf 1 1 q16))) :); let q157 := (HeckeWeil.Money.scale 2 q16 :);
        have q158 := (HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q156) :); have q159 := (HeckeWeil.Money.payLeft _ _ _ (q29 + (q31 + q151)) _ q158 :); have q161 := (HeckeWeil.Money.payRight _ _ _ q31 _
        (@HeckeWeil.Money.payRight 1 q35 _ q33 q34 (@HeckeWeil.Money.payLeaf 1 1 q34)) :); have q163 := (HeckeWeil.Money.payRight _ _ _ (q132 + (q157 + q162)) _ (HeckeWeil.Money.payRight _ _ _ q29 _ q161) :);
        have q164 := (HeckeWeil.Money.payRight _ _ _ q132 _ (@HeckeWeil.Money.payRight 1 q162 _ q157 b (@HeckeWeil.Money.payLeft 1 _ _ q10 b (@HeckeWeil.Money.payLeaf 1 1 b))) :); have q166 := (HeckeWeil.Money.payLeft _ _ _ q38 _
        (@HeckeWeil.Money.payRight 1 q42 _ q132 q16 (@HeckeWeil.Money.payLeft 1 q17 q157 _ q16 (@HeckeWeil.Money.payLeaf 1 1 q16))) :); have q167 := (HeckeWeil.Money.payLeft _ _ _ q42 _ (@HeckeWeil.Money.payRight 1 q105 _ q18 q15
        (@HeckeWeil.Money.payRight 1 q104 q20 q19 q15 (@HeckeWeil.Money.payLeaf 0 1 q15))) :); have q173 := (fun (q92 : q34 ≤ b) (q93 : q30 ≤ b) (q94 : q9 < q16) (q95 : q32 ≤ q34) (q96 : q32 = q32) (q97 : -q27 ≤ q30) (q98 : q27 = q27)
        (q99 : q25 = q25) (q100 : q15 = q15) (q101 : q10 = HeckeWeil.Money.scale 2 b) => have q111 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q103) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q107 q110)
        (HeckeWeil.Money.weakenEq _ _ q100) :); have q112 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ q41 _ _ q10 q43 q47 (@HeckeWeil.Money.flipEq q10 _ q101)) q111 :); have q118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q115
        (HeckeWeil.Money.payNeg _ _ _ _ q117) (HeckeWeil.Money.weakenEq _ _ q99) :); have q129 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q121 _ q120) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q124 q128)
        (HeckeWeil.Money.weakenEq _ _ q98) :); have q137 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q135 (HeckeWeil.Money.payRight _ _ _ q133 _ q136) (HeckeWeil.Money.flipEq _ _ q96) :); have q138 := (HeckeWeil.Money.stepLL _ _ _ q118
        (HeckeWeil.Money.stepLL _ _ _ q129 q137) :); have q148 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q146 (HeckeWeil.Money.payRight _ _ _ q133 _ q147) q95 :); have q154 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (HeckeWeil.Money.payLeft _ _ _ q152 _ q150) q153 q94 :); have q155 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q143 q97) (HeckeWeil.Money.stepLT _ _ _ q148 q154) :);
        have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q152 _ q30 (@HeckeWeil.Money.payRight 1 _ _ q29 q30 (@HeckeWeil.Money.payLeft 1 q31 q144 q151 q30 (HeckeWeil.Money.payLeaf 1 1 q30)))) q159 q93 :);
        have q165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q163 (HeckeWeil.Money.payLeft _ _ _ q38 _ q164) q92 :); have q172 := (fun (q102 : 0 ≤ q15) => have q168 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.absPos _ q102) :);
        have q169 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q166 (HeckeWeil.Money.payLeft _ _ _ q38 _ q167) q168 :); have q170 := (HeckeWeil.Money.stepLL _ _ _ q160 (HeckeWeil.Money.stepLL _ _ _ q165 q169) :);
        have q171 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q112 q138) (HeckeWeil.Money.stepTL _ _ _ q155 q170) :); (HeckeWeil.Money.crash _ q171 :) :); (HeckeWeil.Money.refuteLe _ _ q172 :) :);
        have q174 := (HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ b q34 b (@HeckeWeil.Money.NormLemma.co abs _ q32 (@HeckeWeil.Money.Translate.rsub q23 q13)) (@HeckeWeil.Money.NormLemma.rr b)) (ht q2) :);
        have q177 := (HeckeWeil.Money.NormLemma.co abs _ _ (HeckeWeil.Money.Translate.rsub q12 q13) :); have q183 := (HeckeWeil.Money.payLeft _ _ _ q78 _ (@HeckeWeil.Money.payRight 1 _ q75 q24 q27 (@HeckeWeil.Money.payRight 1 q28 _ q26 q27
        (@HeckeWeil.Money.payLeaf 1 1 q27))) :); let q184 := (q21 + q89 :); have q185 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q184 _ q183) (@HeckeWeil.Money.payRight 1 _ _ q184 q30
        (@HeckeWeil.Money.payRight 1 q78 _ q29 q30 (@HeckeWeil.Money.payLeft 1 q31 q144 _ q30 (HeckeWeil.Money.payLeaf 1 1 q30)))) (HeckeWeil.Money.DB.absA q27) :); have q186 := (HeckeWeil.Money.payRight _ _ _ q29 _
        (@HeckeWeil.Money.payRight 1 _ q36 q144 q32 (@HeckeWeil.Money.payLeft 1 _ q33 q35 q32 (@HeckeWeil.Money.payLeaf 0 1 q32))) :); have q187 := (HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q184 _ q186) :);
        have q188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q187 (@HeckeWeil.Money.payRight 1 _ q152 q184 q34 q147) (HeckeWeil.Money.DB.absB q32) :); have q190 := (HeckeWeil.Money.payLeft _ _ _ q152 _ (@HeckeWeil.Money.payRight 1 _ _ q21 q16
        (@HeckeWeil.Money.payLeft 1 _ q17 q40 q16 (@HeckeWeil.Money.payLeaf 0 1 q16))) :); have q192 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q152 _ q34 q147) (@HeckeWeil.Money.payLeft 1 _ _ _ b
        (@HeckeWeil.Money.payRight 1 _ _ q21 b (@HeckeWeil.Money.payRight 1 q40 q162 q17 b q156))) q174 :); have q193 := (HeckeWeil.Money.payRight _ _ _ q21 _ (@HeckeWeil.Money.payRight 1 q162 _ q17 b (@HeckeWeil.Money.payLeft 1 _ _ q10 b
        (@HeckeWeil.Money.payLeaf 1 1 b))) :); have q198 := (fun (q6 : q4 = q5) => have q175 := (@congrArg _ Prop _ _ (fun _a => |dist P _a - r q1.val| ≤ b) q6 :); have q176 := (HeckeWeil.Money.Translate.yes _ _
        (@HeckeWeil.Money.Translate.r_le _ b q30 b (@HeckeWeil.Money.NormLemma.co abs _ q27 (@HeckeWeil.Money.Translate.rsub q23 q12)) (@HeckeWeil.Money.NormLemma.rr b)) (Eq.mp q175 (ht q1)) :);
        have q194 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q38 _ _ q30 (@HeckeWeil.Money.payRight 1 q37 _ q29 q30 (@HeckeWeil.Money.payLeft 1 q31 q144 q36 q30 (HeckeWeil.Money.payLeaf 1 1 q30))))
        (HeckeWeil.Money.payLeft _ _ _ q38 _ q193) q176 :); have q197 := (fun (q7 : ¬|r q1.val - r q2.val| ≤ 2 * b) => have q179 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q177 q178) q7 :);
        have q180 := (HeckeWeil.Money.protectCut _ q173 q174 q176 (HeckeWeil.Money.refuteLe _ _ q179) (HeckeWeil.Money.DB.absA q32) (HeckeWeil.Money.NormLemma.rr q32) (HeckeWeil.Money.DB.absB q27) (HeckeWeil.Money.NormLemma.rr q27)
        (HeckeWeil.Money.NormLemma.rr q25) (HeckeWeil.Money.NormLemma.rr q15) (HeckeWeil.Money.DB.mulScale 1 0 b) :); have q181 := (HeckeWeil.Money.DB.absNeg _ (HeckeWeil.Money.relax _ _ q180) :);
        have q182 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q82 _ q88) q91 (HeckeWeil.Money.weakenEq _ _ q181) :); have q189 := (HeckeWeil.Money.stepLL _ _ _ q182 (HeckeWeil.Money.stepLL _ _ _ q185 q188) :);
        have q191 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q184 q152 q9 (@HeckeWeil.Money.payRight 1 _ q89 q21 q9 (@HeckeWeil.Money.payRight 1 q40 q45 _ q9 q149))) q190 (HeckeWeil.Money.refuteLe _ _ q179) :);
        have q195 := (HeckeWeil.Money.stepTL _ _ _ q191 (HeckeWeil.Money.stepLL _ _ _ q192 q194) :); have q196 := (HeckeWeil.Money.stepLT _ _ _ q87 (HeckeWeil.Money.stepLT _ _ _ q189 q195) :); (HeckeWeil.Money.crash _ q196 :) :);
        (Subtype.ext (hg _ _ (byContradiction q197)) :) :); let q206 := (dist q4 q5 :); let q207 := (Real.log q206 :); let q209 := (HeckeWeil.Money.scale 10000 q207 + q208 :); let q210 := (q206 * Nat.cast n :);
        let q211 := (Real.log q210 :); let q212 := (HeckeWeil.Money.scale 10000 q211 :); let q213 := (HeckeWeil.Money.scale 20000 (Real.log 1) + q212 :); let q214 := (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69330000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q213 :); have q215 := (HeckeWeil.Money.payRight _ _ _ q214 _ (HeckeWeil.Money.payRight _ _ _ q209 _ q205) :); have q219 := (HeckeWeil.Money.payRight _ _ _ q214 _
        (HeckeWeil.Money.payRight _ _ _ q209 _ q218) :); have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q215 (HeckeWeil.Money.payNeg _ _ _ _ q219) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q201)) :);
        have q221 := (HeckeWeil.Money.payLeft _ _ _ q212 _ (HeckeWeil.Money.payLeaf 20000 20000 (Real.log 1)) :); have q222 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69330000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q221 :); let q224 := (q209 + (q223 + q217) :); have q225 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 20000 _) (HeckeWeil.Money.payLeft _ _ _ q224 _ q222)
        (HeckeWeil.Money.flipEq _ _ Real.log_one) :); let q228 := (HeckeWeil.Money.scale 30000 (Real.log 1) + q212 :); have q229 := (HeckeWeil.Money.payLeft _ _ _ q224 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q227) :);
        let q230 := (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q228 :); have q231 := (HeckeWeil.Money.payScale 10000 2 (q230 + q224)
        (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q228 + q224) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q229 :);
        have q232 := (HeckeWeil.Money.payLeft _ _ _ q212 _ (HeckeWeil.Money.payLeaf 30000 10000 (Real.log 1)) :); have q233 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69330000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q232 :); have q234 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q231 (HeckeWeil.Money.payLeft _ _ _ q224 _ q233) :); have q237 := (HeckeWeil.Money.payRight _ _ _ q230 _
        (HeckeWeil.Money.payRight _ _ _ q209 _ q236) :); have q238 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q234 q237 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)) :);
        have q239 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 10000 q211) :); have q240 := (HeckeWeil.Money.payRight _ _ _
        (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q239 :); have q242 := (HeckeWeil.Money.payLeft _ _ _ (q209 + q241) _ q240 :);
        have q243 := (HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeaf 10000 10000 q207) :); let q244 := (HeckeWeil.Money.scale 0 q211 :); let q245 := (HeckeWeil.Money.scale 30000 (Real.log 1) + q244 :);
        let q246 := (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q245 :); have q247 := (HeckeWeil.Money.payRight _ _ _ q246 _
        (HeckeWeil.Money.payLeft _ _ _ q241 _ q243) :); let q249 := (HeckeWeil.Money.scale 20000 q207 :); have q250 := (HeckeWeil.Money.payLeft _ _ _ q241 _ (HeckeWeil.Money.payRight _ _ _ q249 _ q248) :);
        have q251 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q247 (HeckeWeil.Money.payRight _ _ _ q246 _ q250) :); have q252 := (@dist_eq_norm Pt NormedAddCommGroup.toSeminormedAddCommGroup q4 q5 :); have q253 := (@congrArg _ Prop _ _
        (fun _a => 1 ≤ Nat.cast n * _a) (Eq.symm q252) :); have q254 := (@smul_sub ℕ Pt instNormedAddCommGroupPt.toAddGroup DistribMulAction.toDistribSMul n q4 q5 :); have q255 := (id (@congrArg _ Prop _ _ (fun _a => _a = 0) q254) :);
        have q256 := (@sub_eq_zero Pt instNormedAddCommGroupPt.toAddGroup (n • q4) (n • q5) :); have q257 := (@congrArg _ Prop _ _ (fun _a => _a) (propext q256) :); have q258 := (Eq.mpr (id q257) (@congrArg _ Pt _ _ Subtype.val q3) :);
        have q259 := (Iff.mpr (@mem_grid n (q4 - q5)) (Eq.mpr q255 q258) :); have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ q246 _
        (@HeckeWeil.Money.payRight 10000 _ q241 _ _ q236)) (HeckeWeil.Money.payRight _ _ _ q246 _ q250)) (@HeckeWeil.Money.payRight 10000 _ _ q246 q204 (@HeckeWeil.Money.payRight 10000 _ _ _ q204 q218)) q270 :); let q273 := (q249 + q208 :);
        let q275 := (q273 + q274 :); have q276 := (HeckeWeil.Money.payLeft _ _ _ q275 _ (HeckeWeil.Money.payLeft _ _ _ q245 _ q272) :); let q277 := (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 69310000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q245 + q275 :); have q278 := (HeckeWeil.Money.payScale 6932 6931 q277 (q246 + q275) 1 q276 :); have q281 := (HeckeWeil.Money.payLeft _ _ _ q275 _ (HeckeWeil.Money.payLeft _ _ _ q245 _ q280) :);
        let q282 := (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 138630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q245 + q275 :); have q283 := (HeckeWeil.Money.payScale 6932 10000 q277 q282 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) q281 :); have q284 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q278 q283 HeckeWeil.Money.LogConst.lower :); have q287 := (HeckeWeil.Money.payLeft _ _ _ q275 _
        (HeckeWeil.Money.payLeft _ _ _ q245 _ q286) :); let q288 := (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q245 + q275 :);
        have q289 := (HeckeWeil.Money.payScale 6931 10000 q288 q282 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q287 :); have q290 := (HeckeWeil.Money.payScale 6931 6932 q288
        (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q245 + q275) 1 (@HeckeWeil.Money.payLeft 48045692 _ _ q275 _ (@HeckeWeil.Money.payLeft 48045692 _ _ q245 _
        (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1)))) :); have q291 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q289 q290 HeckeWeil.Money.LogConst.upper :); have q292 := (HeckeWeil.Money.payLeft _ _ _ q244 _
        (HeckeWeil.Money.payLeaf 20000 10000 (Real.log 1)) :); have q293 := (HeckeWeil.Money.payRight 10000 (HeckeWeil.Money.scale 20000 (Real.log 1) + q244) q245 (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) (Real.log 1) q292 :); let q298 := (q209 + q274 :); have q299 := (HeckeWeil.Money.payLeft _ _ _ q298 _ (HeckeWeil.Money.payLeft _ _ _ q213 _ q297) :);
        let q300 := (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q213 :); have q301 := (HeckeWeil.Money.payScale 10000 1 (q300 + q298) (q214 + q298) (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) q299 :); have q307 := (fun (q302 : 0 < q210) (q303 : @LE.le ℝ _ 0 (Nat.cast n)) => have q306 := (fun (q304 : q206 ≤ 0) => HeckeWeil.Money.absurdLe _ _
        (HeckeWeil.Money.DB.mulBN _ _ q304 q303) q302 :); (HeckeWeil.Money.refuteLe _ _ q306 :) :); let q310 := (dist P q4 :); let q311 := (q310 + q23 :); have q317 := (HeckeWeil.Money.payRight _ _ _ q316 _
        (@HeckeWeil.Money.payRight 1 _ _ q24 q311 (@HeckeWeil.Money.payLeaf 0 1 q311)) :); let q318 := (HeckeWeil.Money.scale 1 q206 :); let q319 := (HeckeWeil.Money.scale 1 q310 :); have q320 := (HeckeWeil.Money.payRight _ _ _
        (q318 + q319) _ q317 :); have q321 := (HeckeWeil.Money.payRight _ _ _ q318 _ (HeckeWeil.Money.payLeaf 1 1 q310) :); let q322 := (HeckeWeil.Money.scale 0 q311 :); have q323 := (HeckeWeil.Money.payLeft 1 (q318 + q319)
        (q318 + HeckeWeil.Money.scale 2 q310) (q316 + (q24 + q322)) q310 q321 :); have q324 := (HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeaf 1 1 q23) :); have q325 := (HeckeWeil.Money.payRight 1 (q24 + q322)
        (HeckeWeil.Money.scale 2 q23 + q322) q316 q23 q324 :); have q326 := (HeckeWeil.Money.payRight _ _ _ (q318 + HeckeWeil.Money.scale 2 q310) _ q325 :); have q329 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 q202) _
        (@HeckeWeil.Money.payRight 1 q322 _ q24 q311 (@HeckeWeil.Money.payLeaf 0 1 q311)) :); let q330 := (HeckeWeil.Money.scale 0 q206 + HeckeWeil.Money.scale 2 q310 :); let q333 := (q24 + HeckeWeil.Money.scale 1 q311 :);
        have q334 := (HeckeWeil.Money.payScale 1 2 (q330 + (q332 + q333)) (q330 + (HeckeWeil.Money.scale 3 q202 + q333)) q202 (@HeckeWeil.Money.payRight 2 _ _ q330 q202 (@HeckeWeil.Money.payLeft 2 _ _ _ q202
        (@HeckeWeil.Money.payLeaf 1 2 q202))) :); have q340 := (fun (q309 : q311 = q311) (q312 : q23 ≤ q202) (q313 : q206 ≤ q311) (q314 : q310 ≤ q202) => have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q320
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q323 q326) (HeckeWeil.Money.weakenEq _ _ q309) :); have q328 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q326 (@HeckeWeil.Money.payRight 1 _ _ _ q202 (@HeckeWeil.Money.payLeft 1 q316 _ _ q202
        (@HeckeWeil.Money.payLeaf 2 1 q202))) q312 :); have q331 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q206 (@HeckeWeil.Money.payLeft 1 _ q318 _ q206 (@HeckeWeil.Money.payLeaf 0 1 q206)))
        (HeckeWeil.Money.payRight _ _ _ q330 _ q329) q313 :); have q336 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q310 q321) (@HeckeWeil.Money.payRight 1 _ _ _ q202
        (@HeckeWeil.Money.payLeft 1 q332 q316 q333 q202 (@HeckeWeil.Money.payLeaf 1 1 q202))) q314 :); have q339 := (fun (q315 : q316 < q206) => have q335 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q334 (@HeckeWeil.Money.payLeft 1 q330 _ _ q206
        (@HeckeWeil.Money.payLeft 1 _ q318 _ q206 (@HeckeWeil.Money.payLeaf 0 1 q206))) q315 :); have q337 := (HeckeWeil.Money.stepLT _ _ _ q331 (HeckeWeil.Money.stepTL _ _ _ q335 q336) :); have q338 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q327 q328) q337 :); (HeckeWeil.Money.crash _ q338 :) :); (HeckeWeil.Money.refuteLt _ _ q339 :) :); have q346 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q23)
        (HeckeWeil.Money.NormLemma.tr _ _ _ q342 q345) :); have q348 := (HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payLeaf 0 1 q13) :); let q349 := (q24 + q332 :); let q350 := (q13 + b :);
        let q351 := (HeckeWeil.Money.scale 1 q350 + q19 :); let q352 := (q351 + q36 :); have q353 := (HeckeWeil.Money.payLeft _ _ _ q352 _ (HeckeWeil.Money.payRight _ _ _ q349 _ q348) :);
        have q354 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q353 (@HeckeWeil.Money.payLeft 1 _ _ q352 b (@HeckeWeil.Money.payRight 1 _ _ q349 b (@HeckeWeil.Money.payRight 1 q39 _ _ b (HeckeWeil.Money.payLeaf 0 1 b)))) :);
        have q355 := (HeckeWeil.Money.payRight _ _ _ (q349 + (HeckeWeil.Money.scale 0 q13 + q39)) _ (@HeckeWeil.Money.payLeft 1 q351 _ q36 q350 (@HeckeWeil.Money.payLeft 1 _ _ q19 q350 (@HeckeWeil.Money.payLeaf 1 1 q350))) :);
        have q356 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q350) :); have q357 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q14) :); let q358 := (HeckeWeil.Money.scale 2 q350 + q19 :);
        let q359 := (q358 + q36 :); have q360 := (HeckeWeil.Money.payLeft _ _ _ q359 _ (HeckeWeil.Money.payRight _ _ _ q349 _ q348) :); let q361 := (HeckeWeil.Money.scale 1 q13 + q39 :); let q362 := (q349 + q361 :);
        have q363 := (HeckeWeil.Money.payRight _ _ _ q362 _ (@HeckeWeil.Money.payLeft 1 q358 _ q36 q14 (@HeckeWeil.Money.payRight 1 q19 _ _ q14 (HeckeWeil.Money.payLeaf 1 1 q14))) :); have q364 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payNeg _ _ _ _ q360) q363 q357 :); have q365 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q362 q359 q23 (@HeckeWeil.Money.payLeft 1 _ q349 q361 q23
        (@HeckeWeil.Money.payLeft 1 q71 q24 q332 q23 (HeckeWeil.Money.payLeaf 0 1 q23)))) q363 :); have q366 := (HeckeWeil.Money.payRight _ _ _ q358 _ (@HeckeWeil.Money.payLeft 1 q33 _ q35 q32 (@HeckeWeil.Money.payLeaf 1 1 q32)) :);
        let q367 := (q71 + q332 + q361 :); have q368 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q32) :); have q369 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q365 (HeckeWeil.Money.payRight _ _ _ q367 _ q366) q368 :);
        have q370 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q354 q355 q356) (HeckeWeil.Money.stepLL _ _ _ q364 q369) :); have q371 := (HeckeWeil.Money.payRight _ _ _ q358 _
        (@HeckeWeil.Money.payRight 1 q35 _ q33 q34 (@HeckeWeil.Money.payLeaf 1 1 q34)) :); have q372 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q367 _ q366) (HeckeWeil.Money.payRight _ _ _ q367 _ q371)
        (HeckeWeil.Money.DB.absA q32) :); have q373 := (HeckeWeil.Money.payRight _ _ _ q71 _ (HeckeWeil.Money.payLeaf 0 1 q202) :); let q374 := (q358 + q151 :); have q375 := (HeckeWeil.Money.payLeft _ _ _ q374 _
        (HeckeWeil.Money.payLeft _ _ _ q361 _ q373) :); have q378 := (HeckeWeil.Money.payLeft _ _ _ q19 _ (HeckeWeil.Money.payLeaf 1 1 q350) :); have q380 := (HeckeWeil.Money.payRight _ _ _ (q24 + q379 + q361) _
        (HeckeWeil.Money.payLeft _ _ _ q151 _ q378) :); have q381 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q350) (HeckeWeil.Money.NormLemma.tr _ _ _ q342 q345) :);
        have q382 := (HeckeWeil.Money.Translate.yes _ _ q381 (hr q2.val) :); have q383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q380 (@HeckeWeil.Money.payLeft 1 _ q362 _ q202 (@HeckeWeil.Money.payLeft 1 _ q349 q361 q202
        (@HeckeWeil.Money.payRight 1 q379 q332 q24 q202 (HeckeWeil.Money.payLeaf 0 1 q202)))) q382 :); have q384 := (HeckeWeil.Money.payRight _ _ _ q351 _ (@HeckeWeil.Money.payRight 1 q35 _ q33 q34 (@HeckeWeil.Money.payLeaf 1 1 q34)) :);
        have q385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q362 _ q384) (@HeckeWeil.Money.payLeft 1 q362 _ q352 b (@HeckeWeil.Money.payRight 1 q361 _ q349 b (@HeckeWeil.Money.payRight 1 q39 _ _ b
        (HeckeWeil.Money.payLeaf 0 1 b)))) q174 :); have q388 := (fun (q347 : ¬q23 ≤ 1 / (4 * Nat.cast n)) => have q376 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ q346 q347) :);
        have q377 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q375 (@HeckeWeil.Money.payLeft 1 _ _ q374 q23 (@HeckeWeil.Money.payLeft 1 _ _ q361 q23 (@HeckeWeil.Money.payLeft 1 q71 q24 _ q23 (HeckeWeil.Money.payLeaf 0 1 q23)))) q376 :);
        have q386 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q372 q377) (HeckeWeil.Money.stepLL _ _ _ q383 q385) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q370 q386) :) :);
        have q389 := (HeckeWeil.Money.Translate.yes _ _ q346 (byContradiction q388) :); have q390 := (@dist_triangle_left Pt NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace q4 q5 P :);
        have q391 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q310) (HeckeWeil.Money.NormLemma.tr _ _ _ q342 q345) :); have q393 := (HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payLeaf 0 1 q12) :);
        let q394 := (q319 + q332 :); let q395 := (q12 + b :); let q396 := (HeckeWeil.Money.scale 1 q395 + q26 :); let q397 := (q310 + q25 :); let q398 := (HeckeWeil.Money.scale 1 q397 :); let q399 := (|q397| :);
        let q400 := (q398 + HeckeWeil.Money.scale 1 q399 :); let q401 := (q396 + q400 :); have q402 := (HeckeWeil.Money.payLeft _ _ _ q401 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q393) :); have q403 := (HeckeWeil.Money.payLeft _ _ _ q401 _
        (@HeckeWeil.Money.payRight 1 _ _ q394 b (@HeckeWeil.Money.payRight 1 q39 _ q18 b (HeckeWeil.Money.payLeaf 0 1 b))) :); have q404 := (HeckeWeil.Money.payRight _ _ _ (q394 + (HeckeWeil.Money.scale 0 q12 + q39)) _
        (@HeckeWeil.Money.payLeft 1 q396 _ q400 q395 (@HeckeWeil.Money.payLeft 1 _ _ q26 q395 (@HeckeWeil.Money.payLeaf 1 1 q395))) :); have q405 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q395) :);
        have q406 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q402 q403) q404 q405 :); have q407 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q395) _ (HeckeWeil.Money.payLeaf 1 1 q25) :);
        let q408 := (q18 + q39 :); let q409 := (q394 + q408 :); have q410 := (HeckeWeil.Money.payRight _ _ _ q409 _ (HeckeWeil.Money.payLeft _ _ _ q400 _ q407) :); have q411 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (@HeckeWeil.Money.payNeg 1 _ _ q12 (@HeckeWeil.Money.payLeft 1 _ _ _ q12 (HeckeWeil.Money.payRight _ _ _ q394 _ q393))) q410 q67 :); let q412 := (HeckeWeil.Money.scale 2 q395 + q26 :); let q413 := (q412 + q400 :);
        have q414 := (HeckeWeil.Money.payLeft _ _ _ q413 _ (@HeckeWeil.Money.payLeft 1 _ q394 q408 q310 (@HeckeWeil.Money.payLeft 1 _ q319 q332 q310 (@HeckeWeil.Money.payLeaf 0 1 q310))) :);
        let q415 := (HeckeWeil.Money.scale 0 q310 + q332 + q408 :); have q416 := (HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payRight 1 q400 _ q412 q397 (@HeckeWeil.Money.payLeft 1 q398 _ _ q397
        (@HeckeWeil.Money.payLeaf 1 1 q397))) :); have q417 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q397) :); have q418 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q414 q410) q416 q417 :);
        have q419 := (HeckeWeil.Money.stepLL _ _ _ q406 (HeckeWeil.Money.stepLL _ _ _ q411 q418) :); have q420 := (HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payRight 1 q400 _ q412 q399
        (@HeckeWeil.Money.payRight 1 _ _ q398 q399 (@HeckeWeil.Money.payLeaf 1 1 q399))) :); have q421 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q416 q420 (HeckeWeil.Money.DB.absA q397) :); have q422 := (HeckeWeil.Money.payLeft _ _ _ q379 _
        (HeckeWeil.Money.payLeaf 0 1 q310) :); have q423 := (HeckeWeil.Money.payLeft 1 (HeckeWeil.Money.scale 0 q310 + q379) (q319 + q379) q408 q310 q422 :); let q424 := (q398 + HeckeWeil.Money.scale 2 q399 :); let q425 := (q412 + q424 :);
        have q428 := (HeckeWeil.Money.payLeft _ _ _ q26 _ (HeckeWeil.Money.payLeaf 1 1 q395) :); have q429 := (HeckeWeil.Money.payRight _ _ _ (q319 + q379 + q408) _ (HeckeWeil.Money.payLeft _ _ _ q424 _ q428) :);
        have q430 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q395) (HeckeWeil.Money.NormLemma.tr _ _ _ q342 q345) :); have q431 := (HeckeWeil.Money.Translate.yes _ _ q430 (hr q1.val) :);
        have q432 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q429 (@HeckeWeil.Money.payLeft 1 _ q409 _ q202 (@HeckeWeil.Money.payLeft 1 _ q394 q408 q202 (@HeckeWeil.Money.payRight 1 q379 q332 q319 q202
        (HeckeWeil.Money.payLeaf 0 1 q202)))) q431 :); have q433 := (HeckeWeil.Money.payRight _ _ _ q396 _ (@HeckeWeil.Money.payRight 1 _ _ q398 q399 (@HeckeWeil.Money.payLeaf 1 1 q399)) :); have q434 := (HeckeWeil.Money.Translate.yes _ _
        (@HeckeWeil.Money.Translate.r_le _ b q399 b (@HeckeWeil.Money.NormLemma.co abs _ q397 (@HeckeWeil.Money.Translate.rsub q310 q12)) (HeckeWeil.Money.NormLemma.rr b)) (ht q1) :); have q435 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q409 _ q433) q403 q434 :); have q438 := (fun (q392 : ¬q310 ≤ 1 / (4 * Nat.cast n)) => have q426 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ q391 q392) :);
        have q427 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q415 _ q202 (@HeckeWeil.Money.payLeft 1 _ _ q408 q202 (@HeckeWeil.Money.payRight 1 q379 q332 _ q202 (HeckeWeil.Money.payLeaf 0 1 q202))))
        (HeckeWeil.Money.payLeft _ _ _ q425 _ q423) q426 :); have q436 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q421 q427) (HeckeWeil.Money.stepLL _ _ _ q432 q435) :); (HeckeWeil.Money.crash _
        (HeckeWeil.Money.stepLT _ _ _ q419 q436) :) :); have q439 := (HeckeWeil.Money.Translate.yes _ _ q391 (byContradiction q438) :); have q440 := (HeckeWeil.Money.protectCut _ q340 (HeckeWeil.Money.NormLemma.rr q311) q389 q390 q439 :);
        have q447 := (fun (q199 : q4 ≠ q5) => have q260 := (@norm_grid _ qi1 _ q259 (@Iff.mpr _ _ (@sub_ne_zero Pt _ q4 q5) q199) :); have q261 := (HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ q210
        (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm _ q206)) (Eq.mp q253 q260) :); have q262 := (HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q261 :); have q263 := (HeckeWeil.Money.weakenEq _ _
        (HeckeWeil.Money.DB.mulLogP _ _ q262) :); have q264 := (HeckeWeil.Money.stepLL _ _ _ q238 (HeckeWeil.Money.payLe _ _ _ _ _ _ q242 q251 q263) :); have q265 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q220 q225) q264 :); have q294 := (HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q261 :); have q295 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q293)
        (@HeckeWeil.Money.payLeft 10000 _ _ q275 q211 (@HeckeWeil.Money.payRight 10000 _ q213 _ q211 (@HeckeWeil.Money.payRight 10000 q244 q212 _ q211 (HeckeWeil.Money.payLeaf 0 10000 q211)))) q294 :);
        have q441 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q206) _ q316 _ (@HeckeWeil.Money.Bridge.dyadic _ q202 _ (@HeckeWeil.Money.Bridge.right q202) 1) (HeckeWeil.Money.protectCut _ q307 q262 q308) q440 :);
        have q442 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ q275 _ q207 (@HeckeWeil.Money.payLeft 10000 q209 q273 q274 q207 q243)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q301 q215) q441 :);
        have q443 := (HeckeWeil.Money.stepTL _ _ _ q291 (HeckeWeil.Money.stepLL _ _ _ q295 q442) :); have q444 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q271 q284) q443 :); have q445 := (HeckeWeil.Money.crash _
        (HeckeWeil.Money.stepLT _ _ _ q265 q444) :); (@False.elim (q1 = q2) (byContradiction (fun (q200 : ¬False) => q445)) :) :); (@Or.casesOn _ _ (fun x => q1 = q2) (@eq_or_ne Pt q4 q5) q198 q447 :)
      exact q0 q449); intro hf)
  change #s ≤ 8^2
  simpa only [Fintype.card_coe, Grid.card] using Fintype.card_le_of_injective _ hf

def buffer (ε R : ℝ) := ε * R / 10^6

set_option maxHeartbeats 4000000 in
lemma padding {d : ℕ} (p : ι → Grid d) (he : 0 < ε) (he' : ε < 1)
    (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ (label : Grid d → Grid d) (bad : Finset ι),
      (∀ t : Grid d, dist t.val (label t).val ≤ R) ∧
      (#bad : ℝ) ≤ ε / 2 * Fintype.card ι ∧
      ∀ i ∉ bad, ∀ t : Grid d, dist (p i).val t.val ≤ buffer ε R → label (p i) = label t := by
  let n := ⌈1/R⌉₊
  let m := ⌈128/ε⌉₊
  let : NeZero n := ⟨by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := -R⁻¹
                         have q3 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q2) _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹))
                         let q4 : ℝ := Int.cast ⌊q2⌋
                         let q5 := HeckeWeil.Money.scale 1 q4
                         let q6 := -q4
                         let q7 := HeckeWeil.Money.scale 1 q6
                         let q8 := max q6 0
                         let q9 := HeckeWeil.Money.scale 1 q8
                         let q10 := q7 + q9
                         let q11 := q5 + q10
                         have q12 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q3)
                         have q13 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q2)
                         have q14 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _))) q12 q13
                         have q15 := HeckeWeil.Money.payLeft _ _ _ q10 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                         let q16 := HeckeWeil.Money.scale 2 q4
                         let q17 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 0 q2
                         have q18 := HeckeWeil.Money.payRight 1 q11 (q16 + q10) q17 q4 q15
                         have q19 := HeckeWeil.Money.payLeft _ _ _ q9 _ (HeckeWeil.Money.payLeaf 1 1 q6)
                         let q20 := HeckeWeil.Money.scale 2 q6
                         have q21 := HeckeWeil.Money.payRight 1 q10 (q20 + q9) q16 q6 q19
                         have q22 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q6)
                         have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q18) (HeckeWeil.Money.payRight _ _ _ q17 _ q21) q22
                         let q24 := HeckeWeil.Money.scale 0 q8
                         have q25 := HeckeWeil.Money.payRight 1 q24 q9 q20 q8 (HeckeWeil.Money.payLeaf 0 1 q8)
                         have q26 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payRight _ _ _ q16 _ q25)
                         have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 R) (HeckeWeil.Money.NormLemma.ti1' (R⁻¹))
                         have q28 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q27)
                         have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil (1 / R)) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q28)
                         have q30 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q29 (HeckeWeil.Money.NormLemma.rr 0)
                         have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil (1 / R)) q30
                         have q32 := HeckeWeil.Money.Translate.n_eq _ _ _ _ q31 HeckeWeil.Money.Translate.nzero
                         let q36 := q20 + q24
                         have q37 := HeckeWeil.Money.payLeft _ _ _ q36 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                         have q38 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 R⁻¹) _ (HeckeWeil.Money.payLeaf 0 1 q2)
                         have q39 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q17 _ q37) (HeckeWeil.Money.payLeft _ _ _ (q5 + q36) _ q38) (HeckeWeil.Money.DB.floorA q2)
                         have q40 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeaf 1 1 q6)
                         let q41 := q7 + q24
                         let q42 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 1 q2
                         have q43 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payRight 1 q41 q36 q5 q6 q40)
                         have q44 := HeckeWeil.Money.payRight _ _ _ q7 _ (HeckeWeil.Money.payLeaf 0 1 q8)
                         have q45 := HeckeWeil.Money.payRight 1 (q5 + q41) q11 q42 q8 (HeckeWeil.Money.payRight 1 q41 q10 q5 q8 q44)
                         have q46 := HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q45 (HeckeWeil.Money.DB.maxA q6 0)
                         have q47 := HeckeWeil.Money.stepLT _ _ _ q46 (@HeckeWeil.Money.payLt 0 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q42 _ q11 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                           (HeckeWeil.Money.payLeaf 0 1 (R⁻¹)))) (@HeckeWeil.Money.DB.Same.pos R _ (@HeckeWeil.Money.DB.invSame R) hR))
                         have q49 := fun (q1 : ¬n ≠ 0) => have q33 := (HeckeWeil.Money.Translate.yes _ _ q32 (HeckeWeil.Money.Translate.nnpos _ q1) :); have q34 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q26 (@HeckeWeil.Money.payZero 1 _)
                           (HeckeWeil.Money.weakenEq _ _ q33) :); have q35 := (HeckeWeil.Money.stepLL _ _ _ q14 (HeckeWeil.Money.stepLL _ _ _ q23 q34) :); have q48 := (HeckeWeil.Money.stepLT _ _ _ q35
                           (HeckeWeil.Money.stepLT _ _ _ q39 q47) :); (HeckeWeil.Money.crash _ q48 :)
                         exact byContradiction q49)⟩
  let : NeZero m := ⟨by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := HeckeWeil.Money.scale 0 ε⁻¹
                         let q3 := HeckeWeil.Money.NormLemma.qp 127 0 * ε⁻¹
                         let q4 := HeckeWeil.Money.scale 1 q3
                         let q5 := -q3
                         let q6 := HeckeWeil.Money.scale 1 q5
                         let q7 := q4 + q6
                         let q8 := q2 + q7
                         let q9 : ℝ := Int.cast ⌊q5⌋
                         let q10 := HeckeWeil.Money.scale 1 q9
                         let q11 := -q9
                         let q12 := max q11 0
                         let q13 := HeckeWeil.Money.scale 1 q12
                         let q14 := HeckeWeil.Money.scale 1 q11 + q13
                         let q15 := q10 + q14
                         let q16 := q8 + q15
                         have q17 := HeckeWeil.Money.payScale 1 128 q16 (HeckeWeil.Money.scale 128 ε⁻¹ + q7 + q15) (ε⁻¹) (@HeckeWeil.Money.payLeft 128 _ _ _ _ (@HeckeWeil.Money.payLeft 128 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 128 _)))
                         have q18 := HeckeWeil.Money.payLeft _ _ _ q6 _ (HeckeWeil.Money.payLeaf 1 1 q3)
                         have q19 := HeckeWeil.Money.payRight 1 q7 (HeckeWeil.Money.scale 2 q3 + q6) q2 q3 q18
                         have q20 := HeckeWeil.Money.payScale 1 1 q16 (q2 + (HeckeWeil.Money.scale 2 q3 + q6) + q15) q3 (HeckeWeil.Money.payLeft _ _ _ q15 _ q19)
                         have q21 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 127 0 (ε⁻¹))
                         have q22 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q3) _ (HeckeWeil.Money.payLeaf 0 1 q5)
                         have q23 := HeckeWeil.Money.payLeft _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q2 _ q22)
                         have q24 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q5) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                         have q25 := HeckeWeil.Money.payLeft _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q2 _ q24)
                         have q26 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q5)
                         have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ q23 (HeckeWeil.Money.payNeg _ _ _ _ q25) q26
                         let q28 := HeckeWeil.Money.scale 2 q9
                         have q29 := HeckeWeil.Money.payLeft 1 q10 q28 q14 q9 (HeckeWeil.Money.payLeaf 1 1 q9)
                         let q30 := q2 + (q4 + HeckeWeil.Money.scale 0 q5)
                         have q31 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q30 _ q29)
                         have q32 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payLeaf 1 1 q11)
                         have q33 := HeckeWeil.Money.payRight _ _ _ q30 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q32)
                         have q34 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q11)
                         have q35 := HeckeWeil.Money.stepLL _ _ _ q27 (HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q33 q34)
                         have q36 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q17 q20 q21) q35
                         let q37 := HeckeWeil.Money.scale 2 q11
                         have q38 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payLeaf 0 1 q12)
                         have q39 := HeckeWeil.Money.payRight _ _ _ q30 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q38)
                         have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 126)
                         have q41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 127) (HeckeWeil.Money.NormLemma.rr (ε⁻¹))
                         have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 128 ε) q41
                         have q43 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q42)
                         have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil (128 / ε)) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q43)
                         have q45 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q44 (HeckeWeil.Money.NormLemma.rr 0)
                         have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil (128 / ε)) q45
                         have q47 := HeckeWeil.Money.Translate.n_eq _ _ _ _ q46 HeckeWeil.Money.Translate.nzero
                         let q50 := q37 + HeckeWeil.Money.scale 0 q12
                         have q51 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payLeaf 1 1 q9)
                         have q52 := HeckeWeil.Money.payRight _ _ _ q4 _ (HeckeWeil.Money.payLeaf 0 1 q5)
                         have q53 := HeckeWeil.Money.payLeft _ _ _ (q10 + q50) _ (HeckeWeil.Money.payRight _ _ _ q2 _ q52)
                         have q54 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q30 _ q51) q53 (HeckeWeil.Money.DB.floorA q5)
                         have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q8 q11 (@HeckeWeil.Money.payRight 1 _ q50 q10 q11 (@HeckeWeil.Money.payLeft 1 _ q37 _ q11 (HeckeWeil.Money.payLeaf 1 1 q11))))
                           (@HeckeWeil.Money.payRight 1 _ q15 q8 q12 (@HeckeWeil.Money.payRight 1 _ q14 q10 q12 (@HeckeWeil.Money.payRight 1 _ q13 _ q12 (HeckeWeil.Money.payLeaf 0 1 q12)))) (HeckeWeil.Money.DB.maxA q11 0)
                         have q56 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame ε) he
                         have q57 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 128 q16) (@HeckeWeil.Money.payLeft 128 q8 _ q15 _ (@HeckeWeil.Money.payLeft 128 q2 _ q7 _ (@HeckeWeil.Money.payLeaf 0 128 _))) q56
                         have q60 := fun (q1 : ¬m ≠ 0) => have q48 := (HeckeWeil.Money.Translate.yes _ _ q47 (HeckeWeil.Money.Translate.nnpos _ q1) :); have q49 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q39 (@HeckeWeil.Money.payZero 1 _)
                           (HeckeWeil.Money.weakenEq _ _ q48) :); have q58 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q49 q54) (HeckeWeil.Money.stepLT _ _ _ q55 q57) :);
                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q36 q58) :)
                         exact byContradiction q60)⟩
  let b := buffer ε R
  let r (j : Fin m) := 1/(16*n : ℝ) + j.val * (4*b)
  have hr (j) : r j + b ≤ 1/(4*n) := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                         let q3 := -R⁻¹
                                         let q4 : ℝ := Int.cast ⌊q3⌋
                                         let q5 := -q4
                                         let q6 := max q5 0
                                         let q7 := Real.log q6
                                         let q8 := HeckeWeil.Money.scale 1 q7
                                         have q9 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log R))
                                         let q10 := Real.log R⁻¹
                                         have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q9
                                         have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ q11
                                         have q13 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q12) (@HeckeWeil.Money.payRight 1 _ _ _ q10 (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
                                           (HeckeWeil.Money.flipEq _ _ (Real.log_inv R))
                                         have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2 (Real.log 1))
                                         let q15 := HeckeWeil.Money.scale 2 q10
                                         let q16 := q15 + (HeckeWeil.Money.scale 2 (Real.log R) + q8)
                                         have q17 := HeckeWeil.Money.payZero 2 (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q16)
                                         have q18 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q16 _ q14) q17 (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                         have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q15 _ q9)
                                         have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log 1))
                                         let q21 := HeckeWeil.Money.scale 1 (Real.log R)
                                         have q22 := HeckeWeil.Money.payLeft _ _ _ (q15 + (q21 + q8)) _ q20
                                         have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ q19 q22 (HeckeWeil.Money.DB.logPosLe _ _ hR hR')
                                         have q24 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payLeaf 0 1 q7)
                                         have q25 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q15 _ q24)
                                         let q26 := q21 + HeckeWeil.Money.scale 0 q7
                                         let q27 := q15 + q26
                                         have q28 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q27) (HeckeWeil.Money.scale 2 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q27) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                           (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                         have q29 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q28 (@HeckeWeil.Money.payLeft 1 _ _ q27 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                         have q30 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right 1) 1
                                         let q32 := HeckeWeil.Money.NormLemma.qp 3 0 * q6
                                         have q36 := fun (q31 : 0 < q32) => have q35 := (fun (q33 : q6 ≤ 0) => have q34 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 3 0 q6) q33 :);
                                           (HeckeWeil.Money.absurdLe _ _ q34 q31 :) :); (HeckeWeil.Money.refuteLe _ _ q35 :)
                                         let q40 := HeckeWeil.Money.scale 1 q32
                                         let q41 := HeckeWeil.Money.scale 4 q6
                                         let q46 := HeckeWeil.Money.scale 4 q4
                                         have q47 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeaf 0 4 q3)
                                         let q48 := HeckeWeil.Money.scale 4 R⁻¹
                                         let q49 := HeckeWeil.Money.scale 4 q5
                                         let q50 := q41 + q40
                                         let q51 := q49 + q50
                                         have q52 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payRight _ _ _ q48 _ q47)
                                         let q53 := HeckeWeil.Money.scale 0 q3
                                         have q54 := HeckeWeil.Money.payLeft _ _ _ (q53 + q46) _ (HeckeWeil.Money.payLeaf 0 4 (R⁻¹))
                                         have q55 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q54)
                                         have q57 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payLeaf 4 4 q4)
                                         let q58 := HeckeWeil.Money.scale 0 R⁻¹
                                         have q59 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payRight _ _ _ q58 _ q57)
                                         let q61 := HeckeWeil.Money.scale 8 q5
                                         have q62 := HeckeWeil.Money.payRight _ _ _ q61 _ (@HeckeWeil.Money.payLeft 4 _ q41 q40 q6 (@HeckeWeil.Money.payLeaf 0 4 q6))
                                         let q63 := q58 + (q53 + HeckeWeil.Money.scale 8 q4)
                                         let q64 := HeckeWeil.Money.scale 0 q6
                                         let q65 := q63 + (q61 + (q64 + q40))
                                         have q66 := HeckeWeil.Money.payScale 1 4 q65 (q63 + (q61 + q50)) q6 (HeckeWeil.Money.payRight _ _ _ q63 _ q62)
                                         have q67 := HeckeWeil.Money.payRight _ _ _ q63 _ (@HeckeWeil.Money.payRight 1 _ _ q61 q32 (@HeckeWeil.Money.payRight 1 q40 _ q64 q32 (@HeckeWeil.Money.payLeaf 1 1 q32)))
                                         let q68 := HeckeWeil.Money.scale 2 q32
                                         let q69 := q61 + (q64 + q68)
                                         have q70 := HeckeWeil.Money.payScale 1 1 q65 (q63 + q69) q32 q67
                                         have q73 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payLeaf 0 4 q6)
                                         have q74 := HeckeWeil.Money.payRight 4 (q64 + q68) (q41 + q68) q49 q6 q73
                                         let q75 := HeckeWeil.Money.scale 4 q3 + q46
                                         have q78 := HeckeWeil.Money.payRight _ _ _ q41 _ (HeckeWeil.Money.payLeaf 1 1 q32)
                                         have q79 := HeckeWeil.Money.payRight _ _ _ (q48 + q75) _ (HeckeWeil.Money.payRight _ _ _ q49 _ q78)
                                         have q84 := fun (q37 : q3 = q3) (q38 : q5 = q5) (q39 : q40 = q41) (q42 : q4 ≤ q3) (q43 : q5 ≤ q6) (q44 : 0 < R⁻¹) => have q56 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q55
                                           (HeckeWeil.Money.weakenEq _ _ q37) :); have q60 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q59) (@HeckeWeil.Money.payRight 4 q51 _ _ q5
                                           (@HeckeWeil.Money.payLeft 4 q49 _ q50 q5 (@HeckeWeil.Money.payLeaf 4 4 q5))) (HeckeWeil.Money.flipEq _ _ q38) :); have q71 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q66 q70
                                           (HeckeWeil.Money.flipEq _ _ q39) :); have q72 := (HeckeWeil.Money.stepLL _ _ _ q56 (HeckeWeil.Money.stepLL _ _ _ q60 q71) :); have q76 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@HeckeWeil.Money.payRight 4 _ q69 _ q5 (@HeckeWeil.Money.payLeft 4 q49 q61 _ q5 (@HeckeWeil.Money.payLeaf 4 4 q5))) (HeckeWeil.Money.payRight _ _ _ (q58 + q75) _ q74) q43 :);
                                           have q77 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 4 _ _ _ q4 q3 (@HeckeWeil.Money.payLeft 4 _ q63 q69 q4 (HeckeWeil.Money.payRight _ _ _ q58 _ q57))
                                           (@HeckeWeil.Money.payLeft 4 _ _ q69 q3 (@HeckeWeil.Money.payRight 4 _ _ q58 q3 q47)) q42) q76 :); have q83 := (fun (q45 : q32 ≤ 0) => have q80 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q79
                                           (@HeckeWeil.Money.payZero 1 _) q45 :); have q81 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 3 _ _ _ _ _ (@HeckeWeil.Money.payZero 4 _) (@HeckeWeil.Money.payLeft 4 _ _ _ _
                                           (@HeckeWeil.Money.payLeft 4 q58 q48 q75 _ (HeckeWeil.Money.payLeaf 0 4 (R⁻¹)))) q44) q80 :); have q82 := (HeckeWeil.Money.stepLT _ _ _ q72 (HeckeWeil.Money.stepLT _ _ _ q77 q81) :);
                                           (HeckeWeil.Money.crash _ q82 :) :); (HeckeWeil.Money.refuteLe _ _ q83 :)
                                         have q85 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame R) hR
                                         have q86 := HeckeWeil.Money.protectCut _ q84 (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.DB.mulScale 3 0 q6) (HeckeWeil.Money.DB.floorA q3)
                                           (HeckeWeil.Money.DB.maxA q5 0) q85
                                         let q91 := HeckeWeil.Money.scale 2 R⁻¹
                                         let q93 := q4 + 1
                                         have q95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q3) _ (HeckeWeil.Money.payLeaf 2 2 (R⁻¹))
                                         have q96 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ q95
                                         let q97 := HeckeWeil.Money.scale 2 q4
                                         let q98 := HeckeWeil.Money.scale 2 q5
                                         let q99 := HeckeWeil.Money.scale 2 q6
                                         let q100 := q98 + q99
                                         let q101 := q97 + q100
                                         have q102 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q96)
                                         have q103 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payLeaf 2 2 q3)
                                         have q104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ q103
                                         let q106 := HeckeWeil.Money.scale 2 1 + (q48 + HeckeWeil.Money.scale 4 q3)
                                         have q107 := HeckeWeil.Money.payRight _ _ _ q106 _ (@HeckeWeil.Money.payRight 2 _ q100 q97 q5 (@HeckeWeil.Money.payLeft 2 _ q98 q99 q5 (@HeckeWeil.Money.payLeaf 0 2 q5)))
                                         let q108 := HeckeWeil.Money.scale 0 q5
                                         have q109 := HeckeWeil.Money.payLeft _ _ _ (q108 + q99) _ (HeckeWeil.Money.payLeaf 0 2 q4)
                                         have q110 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q106 _ q109)
                                         have q112 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payLeaf 0 2 q6)
                                         let q113 := HeckeWeil.Money.scale 0 q4
                                         have q114 := HeckeWeil.Money.payRight 2 (q108 + q64) (q108 + q99) q113 q6 q112
                                         have q115 := HeckeWeil.Money.payRight _ _ _ q106 _ (@HeckeWeil.Money.payRight 2 _ _ q113 q5 (@HeckeWeil.Money.payLeft 2 q108 q98 q64 q5 (@HeckeWeil.Money.payLeaf 0 2 q5)))
                                         let q118 := q91 + HeckeWeil.Money.scale 4 q3
                                         let q119 := HeckeWeil.Money.scale 2 1 + q118
                                         let q120 := q98 + q64
                                         let q121 := q113 + q120
                                         have q122 := HeckeWeil.Money.payScale 1 2 (q119 + q121) (q106 + q121) (R⁻¹) (@HeckeWeil.Money.payLeft 2 _ q106 _ _ (@HeckeWeil.Money.payRight 2 _ _ _ _ (@HeckeWeil.Money.payLeft 2 q91 q48 _ _
                                           (HeckeWeil.Money.payLeaf 2 2 (R⁻¹)))))
                                         have q123 := HeckeWeil.Money.payRight _ _ _ q119 _ (@HeckeWeil.Money.payRight 1 q120 _ q113 q6 (@HeckeWeil.Money.payRight 1 q64 _ q98 q6 (@HeckeWeil.Money.payLeaf 0 1 q6)))
                                         let q124 := HeckeWeil.Money.scale 0 1 + q118
                                         let q125 := q98 + HeckeWeil.Money.scale 1 q6
                                         let q126 := q113 + q125
                                         have q127 := HeckeWeil.Money.payScale 1 2 (q124 + q126) (q119 + q126) 1 (@HeckeWeil.Money.payLeft 2 _ q119 _ _ (@HeckeWeil.Money.payLeft 2 _ _ q118 _ (@HeckeWeil.Money.payLeaf 0 2 _)))
                                         have q128 := HeckeWeil.Money.payRight _ _ _ q113 _ (@HeckeWeil.Money.payRight 1 _ q99 q98 q6 (@HeckeWeil.Money.payLeaf 1 1 q6))
                                         have q130 := HeckeWeil.Money.payLeft _ _ _ q100 _ (HeckeWeil.Money.payLeaf 0 2 q4)
                                         let q131 := q91 + HeckeWeil.Money.scale 2 q3
                                         have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + q131) _ q130
                                         have q133 := HeckeWeil.Money.payLeft _ _ _ q131 _ (HeckeWeil.Money.payLeaf 0 2 1)
                                         have q134 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q132 (HeckeWeil.Money.payLeft _ _ _ q101 _ q133)
                                         have q139 := fun (q87 : q3 = q3) (q88 : q5 = q5) (q89 : q6 = q5) (q90 : q91 < q6) (q92 : q3 < q93) => have q105 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q102 (HeckeWeil.Money.payLeft _ _ _ q101 _ q104)
                                           (HeckeWeil.Money.flipEq _ _ q87) :); have q111 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q110 (HeckeWeil.Money.weakenEq _ _ q88) :); have q116 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ q106 _ q114) q115 (HeckeWeil.Money.weakenEq _ _ q89) :); have q117 := (HeckeWeil.Money.stepLL _ _ _ q105 (HeckeWeil.Money.stepLL _ _ _ q111 q116) :);
                                           have q135 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q124 _ q3 (@HeckeWeil.Money.payRight 2 _ q118 _ q3 (@HeckeWeil.Money.payRight 2 _ _ q91 q3
                                           (HeckeWeil.Money.payLeaf 2 2 q3)))) q134 q92 :); have q138 := (fun (q94 : HeckeWeil.Money.scale 2 1 < q6) => have q129 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q127
                                           (HeckeWeil.Money.payRight _ _ _ q124 _ q128) q94 :); have q136 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q122 q123 q90) (HeckeWeil.Money.stepTT _ _ _ q129 q135) :);
                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q117 q136) :) :); (HeckeWeil.Money.refuteLt _ _ q138 :)
                                         have q145 := HeckeWeil.Money.payLeft _ _ _ q53 _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹))
                                         let q146 := HeckeWeil.Money.scale 1 q4
                                         let q147 := q146 + HeckeWeil.Money.scale 1 q5
                                         have q148 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q145)
                                         have q150 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q5) _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                         let q151 := q58 + q53
                                         have q152 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q151 _ q150)
                                         have q154 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                         have q155 := HeckeWeil.Money.payRight _ _ _ q58 _ (HeckeWeil.Money.payLeaf 0 1 q3)
                                         have q156 := HeckeWeil.Money.payLeft _ _ _ (q146 + q98) _ q155
                                         have q158 := HeckeWeil.Money.payRight _ _ _ q146 _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                         let q159 := HeckeWeil.Money.scale 1 R⁻¹ + HeckeWeil.Money.scale 1 q3
                                         have q164 := fun (q140 : q3 = q3) (q141 : q5 = q5) (q142 : q4 ≤ q3) (q143 : 0 < R⁻¹) => have q149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q3
                                           (@HeckeWeil.Money.payRight 1 q53 _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3))) q148 (HeckeWeil.Money.weakenEq _ _ q140) :); have q153 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q152
                                           (@HeckeWeil.Money.payRight 1 _ _ q151 q5 (@HeckeWeil.Money.payRight 1 _ q98 q97 q5 (@HeckeWeil.Money.payLeaf 1 1 q5))) (HeckeWeil.Money.flipEq _ _ q141) :);
                                           have q157 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q151 _ q154) q156 q142 :); have q163 := (fun (q144 : q5 < 0) => have q160 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ q159 _ q158) (HeckeWeil.Money.payZero 1 (q159 + q147)) q144 :); have q161 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ _
                                           (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 q58 _ _ _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹)))) q143) q160 :);
                                           have q162 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q149 q153) (HeckeWeil.Money.stepLT _ _ _ q157 q161) :); (HeckeWeil.Money.crash _ q162 :) :);
                                           (HeckeWeil.Money.refuteLt _ _ q163 :)
                                         have q165 := HeckeWeil.Money.protectCut _ q164 (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.DB.floorA q3) q85
                                         let q167 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q10
                                         have q172 := fun (q166 : q167 < q7) (q168 : 0 < q6) => have q171 := (fun (q169 : q6 ≤ q91) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q6 q7
                                           (HeckeWeil.Money.Bridge.right q6) _ q91 q167 (@HeckeWeil.Money.Bridge.dyadic _ _ q10 (@HeckeWeil.Money.Bridge.right _) 1) q168 q169) q166 :); (HeckeWeil.Money.refuteLe _ _ q171 :)
                                         let q174 := ε * R
                                         let q175 := HeckeWeil.Money.NormLemma.qp 0 999999 * q174
                                         let q176 := Real.log q175
                                         let q177 := q32⁻¹
                                         let q178 := Real.log q177
                                         let q180 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q176
                                         let q182 := Real.log q32
                                         let q183 := Real.log (HeckeWeil.Money.NormLemma.qp 3 0) + q7
                                         let q185 := Real.log q174
                                         let q186 := Real.log (HeckeWeil.Money.NormLemma.qp 0 999999) + q185
                                         let q188 := Real.log ε + Real.log R
                                         let q196 := -q182
                                         let q198 := -Real.log R
                                         have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9228 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 3076 q10)
                                         have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61309 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q200
                                         let q202 := HeckeWeil.Money.scale 3076 (Real.log R) + HeckeWeil.Money.scale 3076 q182
                                         let q203 := HeckeWeil.Money.scale 3076 q7
                                         let q204 := HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q203
                                         let q205 := q202 + q204
                                         let q206 := HeckeWeil.Money.scale 3076 (Real.log ε) + HeckeWeil.Money.scale 3076 q185
                                         let q207 := HeckeWeil.Money.scale 52081 q176
                                         let q208 := q207 + HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 3076 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         let q209 := HeckeWeil.Money.scale 52081 q178 + q206 + q208
                                         have q210 := HeckeWeil.Money.payLeft _ _ _ q209 _ (HeckeWeil.Money.payLeft _ _ _ q205 _ q201)
                                         let q211 := HeckeWeil.Money.scale 0 q10
                                         let q212 := HeckeWeil.Money.scale 9228 (Real.log 1) + q211
                                         let q213 := HeckeWeil.Money.scale 61309 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q212
                                         have q214 := HeckeWeil.Money.payRight _ _ _ q213 _ (@HeckeWeil.Money.payLeft 3076 _ q202 q204 _ (@HeckeWeil.Money.payLeft 3076 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 3076 _)))
                                         have q215 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q209 _ q214)
                                         have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log R)) _ (HeckeWeil.Money.payLeaf 3076 3076 q182)
                                         have q218 := HeckeWeil.Money.payRight _ _ _ q213 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q217)
                                         have q219 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q209 _ q218)
                                         let q220 := HeckeWeil.Money.scale 6152 q182
                                         let q221 := HeckeWeil.Money.scale 0 (Real.log R) + q220
                                         let q222 := q221 + q204
                                         have q223 := HeckeWeil.Money.payRight _ _ _ (q213 + q222) _ (@HeckeWeil.Money.payLeft 3076 _ _ q208 q178 (@HeckeWeil.Money.payLeft 3076 _ _ q206 q178 (@HeckeWeil.Money.payLeaf 52081 3076 q178)))
                                         have q225 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeaf 0 9228 (Real.log 1))
                                         have q226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61309 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q225
                                         let q227 := HeckeWeil.Money.scale 55157 q178
                                         let q228 := q227 + q206
                                         have q229 := HeckeWeil.Money.payLeft _ _ _ (q228 + q208) _ (HeckeWeil.Money.payLeft _ _ _ q222 _ q226)
                                         have q232 := HeckeWeil.Money.payLeaf 0 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         have q233 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 3076 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ (HeckeWeil.Money.payRight _ _ _ q207 _ q232)
                                         have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61309 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q211) + q222) _
                                           (HeckeWeil.Money.payRight _ _ _ q228 _ q233)
                                         have q235 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeaf 0 3076 (Real.log 1))
                                         have q236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61309 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q235
                                         let q237 := q207 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         have q238 := HeckeWeil.Money.payLeft _ _ _ (q228 + (q237 + (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 3076 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q222 _ q236)
                                         have q239 := HeckeWeil.Money.payLeaf 0 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
                                         have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q239
                                         have q241 := HeckeWeil.Money.payRight _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q237 _ q240)
                                         let q242 := HeckeWeil.Money.scale 3076 (Real.log 1) + q211
                                         let q243 := HeckeWeil.Money.scale 61309 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q242 + q222
                                         have q244 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q243 _ q241)
                                         have q246 := HeckeWeil.Money.payLeaf 42853 18456 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q247 := HeckeWeil.Money.payLeft _ _ _ q222 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q246)
                                         let q248 := q228 + (q237 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q249 := HeckeWeil.Money.scale 42853 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q242
                                         let q250 := q249 + q222
                                         have q251 := HeckeWeil.Money.payScale 3076 6 (q250 + q248) (q243 + q248) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q248 _ q247)
                                         have q252 := HeckeWeil.Money.payLeaf 0 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
                                         have q253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q252
                                         have q254 := HeckeWeil.Money.payRight _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q237 _ q253)
                                         have q255 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 (HeckeWeil.Money.payRight _ _ _ q243 _ q254)
                                         have q256 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q239
                                         have q257 := HeckeWeil.Money.payRight _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q237 _ q256)
                                         have q259 := HeckeWeil.Money.payRight _ _ _ q249 _ (@HeckeWeil.Money.payRight 3076 _ q204 q221 _ (@HeckeWeil.Money.payLeft 3076 _ _ q203 _ (@HeckeWeil.Money.payLeaf 0 3076 _)))
                                         let q260 := q237 + (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         let q261 := q228 + q260
                                         have q262 := HeckeWeil.Money.payLeaf 42853 6152 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         let q263 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q203
                                         let q264 := q221 + q263
                                         have q265 := HeckeWeil.Money.payLeft _ _ _ q264 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q262)
                                         have q266 := HeckeWeil.Money.payScale 3076 2 (q249 + q264 + q261) (HeckeWeil.Money.scale 49005 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q242 + q264 + q261) (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q261 _ q265)
                                         have q267 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeaf 3076 3076 (Real.log 1))
                                         have q268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 49005 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q267
                                         have q269 := HeckeWeil.Money.payLeft _ _ _ q261 _ (HeckeWeil.Money.payLeft _ _ _ q264 _ q268)
                                         have q271 := HeckeWeil.Money.payLeft _ _ _ q260 _ (@HeckeWeil.Money.payRight 3076 _ q206 q227 q185 (@HeckeWeil.Money.payRight 3076 _ _ _ q185 (@HeckeWeil.Money.payLeaf 0 3076 q185)))
                                         let q272 := HeckeWeil.Money.scale 6152 (Real.log 1) + q211
                                         let q273 := HeckeWeil.Money.scale 49005 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q272
                                         let q274 := q273 + q264
                                         let q275 := HeckeWeil.Money.scale 0 q185
                                         have q276 := HeckeWeil.Money.payLeft _ _ _ q275 _ (HeckeWeil.Money.payLeaf 3076 3076 (Real.log ε))
                                         have q277 := HeckeWeil.Money.payLeft _ _ _ q260 _ (HeckeWeil.Money.payRight _ _ _ q227 _ q276)
                                         have q278 := HeckeWeil.Money.payRight _ _ _ q273 _ (@HeckeWeil.Money.payLeft 3076 q221 _ q263 _ (@HeckeWeil.Money.payLeft 3076 _ _ q220 _ (@HeckeWeil.Money.payLeaf 0 3076 _)))
                                         let q279 := q227 + (HeckeWeil.Money.scale 6152 (Real.log ε) + q275)
                                         have q280 := HeckeWeil.Money.payLeft _ _ _ (q279 + q260) _ q278
                                         have q281 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q274 _ q277) q280
                                         have q284 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 49005 3076 q176)
                                         have q285 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q284
                                         let q286 := q273 + (HeckeWeil.Money.scale 3076 (Real.log R) + q220 + q263)
                                         have q287 := HeckeWeil.Money.payRight _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q279 _ q285)
                                         let q288 := HeckeWeil.Money.scale 49005 q176
                                         have q289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ (HeckeWeil.Money.payRight _ _ _ q288 _ q232)
                                         have q290 := HeckeWeil.Money.payRight _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q279 _ q289)
                                         have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6152 (Real.log ε)) _ (HeckeWeil.Money.payLeaf 0 3076 q185)
                                         let q292 := q288 + HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         let q293 := q292 + (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         have q294 := HeckeWeil.Money.payLeft _ _ _ q293 _ (HeckeWeil.Money.payRight _ _ _ q227 _ q291)
                                         have q295 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q290 (HeckeWeil.Money.payRight _ _ _ q286 _ q294)
                                         let q297 := q227 + (HeckeWeil.Money.scale 6152 (Real.log ε) + HeckeWeil.Money.scale 3076 q185)
                                         let q298 := q297 + q293
                                         have q299 := HeckeWeil.Money.payLeft _ _ _ q298 _ (@HeckeWeil.Money.payRight 3076 _ _ q273 q182 (@HeckeWeil.Money.payLeft 3076 q202 _ q263 q182 (@HeckeWeil.Money.payRight 3076 _ q220 _ q182
                                           (HeckeWeil.Money.payLeaf 3076 3076 q182))))
                                         have q300 := HeckeWeil.Money.payLeaf 0 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have q301 := HeckeWeil.Money.payRight _ _ _ q202 _ (HeckeWeil.Money.payLeft _ _ _ q203 _ q300)
                                         have q302 := HeckeWeil.Money.payLeft _ _ _ q298 _ (HeckeWeil.Money.payRight _ _ _ q273 _ q301)
                                         have q303 := HeckeWeil.Money.payRight _ _ _ q273 _ (@HeckeWeil.Money.payRight 3076 q204 _ q202 q7 (@HeckeWeil.Money.payRight 3076 q203 _ _ q7 (@HeckeWeil.Money.payLeaf 3076 3076 q7)))
                                         have q304 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q302 (HeckeWeil.Money.payLeft _ _ _ q298 _ q303)
                                         have q306 := HeckeWeil.Money.payLeaf 6152 42853 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         let q307 := q202 + (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 6152 q7)
                                         have q308 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payLeft _ _ _ q272 _ q306)
                                         let q309 := HeckeWeil.Money.scale 6152 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q272 + q307
                                         let q310 := q309 + q298
                                         have q311 := HeckeWeil.Money.payScale 1 42853 q310 (q273 + q307 + q298) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q298 _ q308)
                                         have q312 := HeckeWeil.Money.payRight _ _ _ q309 _ (@HeckeWeil.Money.payRight 3076 q293 _ q297 _ (@HeckeWeil.Money.payRight 3076 _ _ q292 _ (@HeckeWeil.Money.payRight 3076 _ _ _ _ q252)))
                                         let q313 := q292 + (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         have q314 := HeckeWeil.Money.payScale 1 3076 q310 (q309 + (q297 + q313)) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) q312
                                         have q316 := HeckeWeil.Money.payLeft _ _ _ q313 _ (@HeckeWeil.Money.payRight 3076 q206 _ q227 _ (@HeckeWeil.Money.payLeft 3076 _ _ _ _ (HeckeWeil.Money.payLeaf 3076 3076 (Real.log ε))))
                                         have q317 := HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeaf 6152 3076 (Real.log 1))
                                         have q318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6152 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q317
                                         have q319 := HeckeWeil.Money.payLeft _ _ _ (q228 + q313) _ (HeckeWeil.Money.payLeft _ _ _ q307 _ q318)
                                         let q321 := HeckeWeil.Money.scale 6152 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q212 + q307
                                         have q322 := HeckeWeil.Money.payRight _ _ _ q321 _ (@HeckeWeil.Money.payLeft 52081 _ q228 q313 q178 (@HeckeWeil.Money.payLeft 52081 _ q227 q206 q178 (@HeckeWeil.Money.payLeaf 3076 52081 q178)))
                                         have q323 := HeckeWeil.Money.payLeaf 6152 52081 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q324 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q323)
                                         let q325 := HeckeWeil.Money.scale 3076 q178 + q206
                                         let q326 := q325 + q313
                                         let q327 := HeckeWeil.Money.scale 58233 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q212
                                         let q328 := q327 + q307
                                         have q329 := HeckeWeil.Money.payScale 52081 1 (q321 + q326) (q328 + q326) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q326 _ q324)
                                         have q330 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 49005 52081 q176)
                                         have q331 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 3076 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q330
                                         have q332 := HeckeWeil.Money.payRight _ _ _ q328 _ (HeckeWeil.Money.payRight _ _ _ q325 _ q331)
                                         have q334 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 52081 49005 q176)
                                         have q335 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 3076 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q334
                                         have q336 := HeckeWeil.Money.payRight _ _ _ q328 _ (HeckeWeil.Money.payRight _ _ _ q325 _ q335)
                                         have q337 := HeckeWeil.Money.payRight _ _ _ q328 _ (@HeckeWeil.Money.payLeft 49005 q325 _ q208 q178 (@HeckeWeil.Money.payLeft 49005 _ _ q206 q178 (@HeckeWeil.Money.payLeaf 3076 49005 q178)))
                                         have q338 := HeckeWeil.Money.payRight _ _ _ q327 _ (@HeckeWeil.Money.payRight 3076 q204 _ q202 q7 (@HeckeWeil.Money.payRight 3076 q203 _ _ q7 (@HeckeWeil.Money.payLeaf 3076 3076 q7)))
                                         have q339 := HeckeWeil.Money.payLeaf 58233 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q340 := HeckeWeil.Money.payLeft _ _ _ q205 _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q339)
                                         have q341 := HeckeWeil.Money.payScale 3076 1 (q327 + q205 + q209) (q213 + q205 + q209) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q209 _ q340)
                                         have q348 := fun (q173 : q176 < q178) (q179 : q178 < q180) (q181 : q182 = q183) (q184 : q176 = q186) (q187 : q185 = q188) (q189 : Real.log ε < Real.log 1) (q190 : HeckeWeil.Money.scale 42853
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) (q191 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q192 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (q193 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) (q194 : Real.log 1 = 0) (q195 : q178 = q196) (q197 : q10 = q198) =>
                                           have q216 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q210 q215 (HeckeWeil.Money.weakenEq _ _ q197) :); have q224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q219 q223 (HeckeWeil.Money.flipEq _ _ q195) :);
                                           have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q229 (@HeckeWeil.Money.payZero 9228 _) (HeckeWeil.Money.weakenEq _ _ q194) :); have q231 := (HeckeWeil.Money.stepLL _ _ _ q216
                                           (HeckeWeil.Money.stepLL _ _ _ q224 q230) :); have q245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q234 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q238 q244) (@HeckeWeil.Money.weakenEq _ _ q193) :);
                                           have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q255 (HeckeWeil.Money.payRight _ _ _ q250 _ q257) (@HeckeWeil.Money.flipEq _ _ q192) :); have q270 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payLeft _ _ _ q261 _ q259) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q266 q269) (@HeckeWeil.Money.weakenEq _ _ q191) :); have q282 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ q274 _ q271) q281 (HeckeWeil.Money.weakenEq _ _ q187) :); have q283 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q245 q258)
                                           (HeckeWeil.Money.stepLL _ _ _ q270 q282) :); have q296 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q287 q295 (HeckeWeil.Money.weakenEq _ _ q184) :);
                                           have q305 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q299 q304 (HeckeWeil.Money.weakenEq _ _ q181) :); have q315 := (HeckeWeil.Money.stepLL _ _ _ q305
                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q311 q314 q190) :); have q320 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q309 _ q316) q319 q189 :);
                                           have q333 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q322 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q329 q332) q179 :); have q347 := (fun (q199 : q7 ≤ q167) => have q342 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payLeft _ _ _ q209 _ q338) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q341 q210) q199 :); have q343 := (HeckeWeil.Money.stepTL _ _ _
                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q336 q337 q173) q342 :); have q344 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q320 q333) q343 :); have q345 := (HeckeWeil.Money.stepLT _ _ _
                                           (HeckeWeil.Money.stepLL _ _ _ q296 q315) q344 :); have q346 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q231 q283) q345 :); (HeckeWeil.Money.crash _ q346 :) :);
                                           (HeckeWeil.Money.refuteLe _ _ q347 :)
                                         have q372 := HeckeWeil.Money.payLeaf 721946822 360973411 (R⁻¹)
                                         have q373 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 360973411 1) _ q372
                                         let q374 := HeckeWeil.Money.scale 360973411 q4
                                         let q375 := HeckeWeil.Money.scale 360973411 q3 + q374
                                         let q376 := HeckeWeil.Money.scale 360973411 q5
                                         let q377 := HeckeWeil.Money.scale 360973411 q6
                                         let q378 := q376 + q377
                                         let q379 := HeckeWeil.Money.scale 30760000 (Real.log R)
                                         let q380 := HeckeWeil.Money.scale 153800000 (Real.log 1) + q379
                                         let q381 := HeckeWeil.Money.scale 613090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q380
                                         let q382 := q378 + q381
                                         have q383 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payLeft _ _ _ q375 _ q373)
                                         let q384 := HeckeWeil.Money.scale 30760000 q182
                                         let q385 := q384 + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         let q386 := HeckeWeil.Money.scale 30760000 q7
                                         let q387 := HeckeWeil.Money.scale 30760000 q178
                                         let q388 := HeckeWeil.Money.scale 30760000 (Real.log ε)
                                         let q389 := q387 + q388
                                         let q390 := q386 + q389
                                         let q391 := HeckeWeil.Money.scale 30760000 q185
                                         let q392 := HeckeWeil.Money.scale 30760000 q176
                                         let q393 := q391 + q392
                                         let q394 := q393 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q395 := q385 + q390 + q394
                                         have q396 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q395 _ q383)
                                         have q397 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payLeaf 360973411 360973411 q3)
                                         let q398 := HeckeWeil.Money.scale 360973411 1 + HeckeWeil.Money.scale 1082920233 R⁻¹
                                         have q399 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q398 _ q397)
                                         let q401 := HeckeWeil.Money.scale 721946822 q3
                                         have q402 := HeckeWeil.Money.payRight _ _ _ (q398 + (q401 + q374)) _ (@HeckeWeil.Money.payLeft 360973411 _ q378 q381 q5 (@HeckeWeil.Money.payLeft 360973411 q108 q376 q377 q5
                                           (@HeckeWeil.Money.payLeaf 0 360973411 q5)))
                                         have q403 := HeckeWeil.Money.payRight _ _ _ q401 _ (HeckeWeil.Money.payLeaf 0 360973411 q4)
                                         let q404 := q108 + q377
                                         let q405 := q404 + q381
                                         have q406 := HeckeWeil.Money.payLeft _ _ _ q405 _ (HeckeWeil.Money.payRight _ _ _ q398 _ q403)
                                         have q407 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q395 _ q406)
                                         have q409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 30760000 30760000 q182)
                                         have q410 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payLeft _ _ _ q390 _ q409)
                                         let q411 := q398 + (q401 + q113)
                                         let q412 := q411 + q405
                                         have q413 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q412 _ q410)
                                         let q414 := HeckeWeil.Money.scale 61520000 q182
                                         let q415 := q414 + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have q416 := HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payRight 30760000 q389 _ q386 q178 (@HeckeWeil.Money.payLeft 30760000 q387 _ q388 q178
                                           (@HeckeWeil.Money.payLeaf 30760000 30760000 q178)))
                                         have q417 := HeckeWeil.Money.payRight _ _ _ q412 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q416)
                                         have q419 := HeckeWeil.Money.payLeft _ _ _ q379 _ (HeckeWeil.Money.payLeaf 0 153800000 (Real.log 1))
                                         have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 613090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q419
                                         have q421 := HeckeWeil.Money.payRight _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q404 _ q420)
                                         let q422 := HeckeWeil.Money.scale 61520000 q178
                                         let q423 := q422 + q388
                                         let q424 := q386 + q423
                                         let q425 := q415 + q424
                                         have q426 := HeckeWeil.Money.payLeft _ _ _ (q425 + q394) _ q421
                                         have q428 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         have q429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q428
                                         have q430 := HeckeWeil.Money.payRight _ _ _ q425 _ (HeckeWeil.Money.payRight _ _ _ q393 _ q429)
                                         have q431 := HeckeWeil.Money.payRight _ _ _ (q411 + (q404 + (HeckeWeil.Money.scale 613090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q379)))) _ q430
                                         have q432 := HeckeWeil.Money.payLeft _ _ _ q379 _ (HeckeWeil.Money.payLeaf 0 30760000 (Real.log 1))
                                         have q433 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 613090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q432
                                         have q434 := HeckeWeil.Money.payRight _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q404 _ q433)
                                         have q435 := HeckeWeil.Money.payLeft _ _ _ (q425 + (q393 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))) _ q434
                                         have q436 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
                                         have q437 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q436
                                         have q438 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q437
                                         have q439 := HeckeWeil.Money.payRight _ _ _ q425 _ (HeckeWeil.Money.payRight _ _ _ q393 _ q438)
                                         let q440 := HeckeWeil.Money.scale 30760000 (Real.log 1) + q379
                                         let q441 := q411 + (q404 + (HeckeWeil.Money.scale 613090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q440))
                                         have q442 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q441 _ q439)
                                         have q446 := HeckeWeil.Money.payLeaf 428530000 184560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q447 := HeckeWeil.Money.payRight _ _ _ q404 _ (HeckeWeil.Money.payLeft _ _ _ q440 _ q446)
                                         let q448 := q425 + (q393 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))
                                         have q449 := HeckeWeil.Money.payLeft _ _ _ q448 _ (HeckeWeil.Money.payRight _ _ _ q411 _ q447)
                                         let q450 := q411 + (q404 + (HeckeWeil.Money.scale 428530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q440))
                                         have q451 := HeckeWeil.Money.payScale 30760000 6 (q450 + q448) (q441 + q448) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q449
                                         have q452 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
                                         have q453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q452
                                         have q454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q453
                                         have q455 := HeckeWeil.Money.payRight _ _ _ q425 _ (HeckeWeil.Money.payRight _ _ _ q393 _ q454)
                                         have q456 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q451 (HeckeWeil.Money.payRight _ _ _ q441 _ q455)
                                         have q457 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q436
                                         have q458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q457
                                         have q459 := HeckeWeil.Money.payRight _ _ _ q425 _ (HeckeWeil.Money.payRight _ _ _ q393 _ q458)
                                         let q461 := q393 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q462 := HeckeWeil.Money.payLeft _ _ _ q461 _ (@HeckeWeil.Money.payLeft 30760000 _ q415 q424 _ (@HeckeWeil.Money.payRight 30760000 _ _ q414 _ (@HeckeWeil.Money.payLeaf 0 30760000 _)))
                                         have q463 := HeckeWeil.Money.payLeaf 428530000 61520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q464 := HeckeWeil.Money.payRight _ _ _ q404 _ (HeckeWeil.Money.payLeft _ _ _ q440 _ q463)
                                         let q465 := q414 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         let q466 := q465 + q424
                                         let q467 := q466 + q461
                                         have q468 := HeckeWeil.Money.payLeft _ _ _ q467 _ (HeckeWeil.Money.payRight _ _ _ q411 _ q464)
                                         have q469 := HeckeWeil.Money.payScale 30760000 2 (q450 + q467) (q411 + (q404 + (HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q440)) + q467) (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) q468
                                         have q470 := HeckeWeil.Money.payLeaf 30760000 30760000 (Real.log 1)
                                         have q471 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q470)
                                         have q472 := HeckeWeil.Money.payRight _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q404 _ q471)
                                         have q473 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q469 (HeckeWeil.Money.payLeft _ _ _ q467 _ q472)
                                         have q475 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payLeaf 0 30760000 q185)
                                         have q476 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q475
                                         let q477 := HeckeWeil.Money.scale 61520000 (Real.log 1) + q379
                                         let q478 := q411 + (q404 + (HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q477))
                                         have q479 := HeckeWeil.Money.payRight _ _ _ q478 _ (HeckeWeil.Money.payRight _ _ _ q466 _ q476)
                                         have q480 := HeckeWeil.Money.payRight _ _ _ q465 _ (@HeckeWeil.Money.payRight 30760000 q423 _ q386 _ (@HeckeWeil.Money.payRight 30760000 q388 _ q422 _ (@HeckeWeil.Money.payLeaf 30760000 30760000 _)))
                                         let q481 := q275 + q392 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q482 := HeckeWeil.Money.payRight _ _ _ q478 _ (HeckeWeil.Money.payLeft _ _ _ q481 _ q480)
                                         have q483 := HeckeWeil.Money.payLeaf 30760000 30760000 (Real.log R)
                                         have q484 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61520000 (Real.log 1)) _ q483
                                         have q485 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q484
                                         have q486 := HeckeWeil.Money.payRight _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q404 _ q485)
                                         let q487 := HeckeWeil.Money.scale 61520000 (Real.log ε)
                                         let q488 := q422 + q487
                                         let q489 := q386 + q488
                                         let q490 := q465 + q489
                                         have q491 := HeckeWeil.Money.payLeft _ _ _ (q490 + q481) _ q486
                                         have q493 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ (@HeckeWeil.Money.payRight 30760000 _ q392 q275 q176
                                           (@HeckeWeil.Money.payLeaf 0 30760000 q176))
                                         let q494 := HeckeWeil.Money.scale 61520000 (Real.log 1) + HeckeWeil.Money.scale 61520000 (Real.log R)
                                         let q495 := HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q494
                                         let q496 := q411 + (q404 + q495)
                                         have q497 := HeckeWeil.Money.payRight _ _ _ q496 _ (HeckeWeil.Money.payRight _ _ _ q490 _ q493)
                                         have q498 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q428
                                         let q499 := HeckeWeil.Money.scale 0 q176
                                         have q500 := HeckeWeil.Money.payRight _ _ _ (q275 + q499) _ q498
                                         have q501 := HeckeWeil.Money.payRight _ _ _ q496 _ (HeckeWeil.Money.payRight _ _ _ q490 _ q500)
                                         have q502 := HeckeWeil.Money.payLeft _ _ _ q499 _ (HeckeWeil.Money.payLeaf 0 30760000 q185)
                                         have q503 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q502
                                         have q504 := HeckeWeil.Money.payRight _ _ _ q496 _ (HeckeWeil.Money.payRight _ _ _ q490 _ q503)
                                         have q506 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 30760000 30760000 q182)
                                         let q507 := q391 + q499
                                         let q508 := q507 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q509 := HeckeWeil.Money.payLeft _ _ _ q508 _ (HeckeWeil.Money.payLeft _ _ _ q489 _ q506)
                                         have q510 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have q511 := HeckeWeil.Money.payLeft _ _ _ q489 _ (HeckeWeil.Money.payRight _ _ _ q384 _ q510)
                                         have q512 := HeckeWeil.Money.payRight _ _ _ q496 _ (HeckeWeil.Money.payLeft _ _ _ q508 _ q511)
                                         have q513 := HeckeWeil.Money.payLeft _ _ _ q508 _ (@HeckeWeil.Money.payRight 30760000 q489 _ q385 q7 (@HeckeWeil.Money.payLeft 30760000 q386 _ q488 q7
                                           (@HeckeWeil.Money.payLeaf 30760000 30760000 q7)))
                                         have q514 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q512 (HeckeWeil.Money.payRight _ _ _ q496 _ q513)
                                         have q518 := HeckeWeil.Money.payRight _ _ _ q411 _ (@HeckeWeil.Money.payLeft 360973411 _ q404 q495 q6 (@HeckeWeil.Money.payRight 360973411 q64 q377 q108 q6 (@HeckeWeil.Money.payLeaf 0 360973411 q6)))
                                         let q519 := HeckeWeil.Money.scale 61520000 q7
                                         let q520 := q385 + (q519 + q488)
                                         let q521 := q520 + q508
                                         have q522 := HeckeWeil.Money.payRight _ _ _ q411 _ (@HeckeWeil.Money.payLeft 360973411 _ _ q495 q5 (@HeckeWeil.Money.payLeft 360973411 q108 q376 q64 q5 (@HeckeWeil.Money.payLeaf 0 360973411 q5)))
                                         let q524 := q376 + q64
                                         let q525 := q524 + q495
                                         have q526 := HeckeWeil.Money.payLeft _ _ _ q525 _ (@HeckeWeil.Money.payRight 360973411 _ _ q398 q3 (@HeckeWeil.Money.payLeft 360973411 _ q401 q113 q3
                                           (HeckeWeil.Money.payLeaf 360973411 360973411 q3)))
                                         have q527 := HeckeWeil.Money.payLeft _ _ _ q521 _ (@HeckeWeil.Money.payLeft 360973411 _ _ q525 q4 (@HeckeWeil.Money.payRight 360973411 _ q375 q398 q4
                                           (@HeckeWeil.Money.payRight 360973411 q113 q374 _ q4 (HeckeWeil.Money.payLeaf 0 360973411 q4))))
                                         have q528 := HeckeWeil.Money.payLeft _ _ _ q525 _ (@HeckeWeil.Money.payLeft 360973411 q398 _ q375 _ (@HeckeWeil.Money.payLeft 360973411 _ _ _ _ (@HeckeWeil.Money.payLeaf 360973411 360973411 _)))
                                         have q529 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q527 (HeckeWeil.Money.payLeft _ _ _ q521 _ q528)
                                         let q531 := q398 + q375
                                         have q532 := HeckeWeil.Money.payRight _ _ _ q531 _ (@HeckeWeil.Money.payRight 520810000 q495 _ q524 _ (@HeckeWeil.Money.payLeft 520810000 _ _ q494 _ (@HeckeWeil.Money.payLeaf 490050000 520810000 _)))
                                         let q533 := q531 + (q524 + (HeckeWeil.Money.scale 1010860000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q494)) + q521
                                         have q534 := HeckeWeil.Money.payScale 52081 10000 (q531 + q525 + q521) q533 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q521 _ q532)
                                         have q536 := HeckeWeil.Money.payLeaf 582330000 428530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q537 := HeckeWeil.Money.payRight _ _ _ q524 _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q536)
                                         have q538 := HeckeWeil.Money.payLeft _ _ _ q521 _ (HeckeWeil.Money.payRight _ _ _ q531 _ q537)
                                         let q539 := q531 + (q524 + (HeckeWeil.Money.scale 582330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q494))
                                         let q540 := q539 + q521
                                         have q541 := HeckeWeil.Money.payScale 10000 42853 q540 q533 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q538
                                         have q542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q452
                                         have q543 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q542
                                         have q544 := HeckeWeil.Money.payRight _ _ _ q520 _ (HeckeWeil.Money.payRight _ _ _ q507 _ q543)
                                         let q545 := q507 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q546 := q520 + q545
                                         have q547 := HeckeWeil.Money.payScale 10000 3076 q540 (q539 + q546) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (HeckeWeil.Money.payRight _ _ _ q539 _ q544)
                                         have q548 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 582330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q484
                                         have q549 := HeckeWeil.Money.payRight _ _ _ q531 _ (HeckeWeil.Money.payRight _ _ _ q524 _ q548)
                                         have q550 := HeckeWeil.Money.payLeaf 61520000 30760000 (Real.log 1)
                                         have q551 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 582330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q550)
                                         have q552 := HeckeWeil.Money.payRight _ _ _ q531 _ (HeckeWeil.Money.payRight _ _ _ q524 _ q551)
                                         let q556 := HeckeWeil.Money.scale 92280000 (Real.log 1) + q379
                                         let q557 := q524 + (HeckeWeil.Money.scale 582330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q556)
                                         have q558 := HeckeWeil.Money.payLeft _ _ _ q557 _ (@HeckeWeil.Money.payLeft 360973411 q398 _ q375 _ (@HeckeWeil.Money.payRight 360973411 _ _ _ _ (@HeckeWeil.Money.payLeaf 1082920233 360973411 _)))
                                         have q560 := HeckeWeil.Money.payLeaf 30760000 30760000 (Real.log ε)
                                         have q561 := HeckeWeil.Money.payRight _ _ _ q519 _ (HeckeWeil.Money.payRight _ _ _ q422 _ q560)
                                         have q562 := HeckeWeil.Money.payLeft _ _ _ q545 _ (HeckeWeil.Money.payRight _ _ _ q385 _ q561)
                                         let q563 := HeckeWeil.Money.scale 360973411 1 + HeckeWeil.Money.scale 1443893644 R⁻¹ + q375
                                         have q564 := HeckeWeil.Money.payRight _ _ _ (q563 + q557) _ q562
                                         have q565 := HeckeWeil.Money.payLeaf 92280000 30760000 (Real.log 1)
                                         have q566 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 582330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q565)
                                         have q567 := HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q524 _ q566)
                                         have q568 := HeckeWeil.Money.payLeft _ _ _ (q385 + (q519 + q423) + q545) _ q567
                                         have q570 := HeckeWeil.Money.payLeft _ _ _ q388 _ (HeckeWeil.Money.payLeaf 30760000 30760000 q178)
                                         have q571 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q570)
                                         let q572 := HeckeWeil.Money.scale 123040000 (Real.log 1) + q379
                                         let q573 := HeckeWeil.Money.scale 582330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q572
                                         let q574 := q524 + q573
                                         let q575 := q563 + q574
                                         have q576 := HeckeWeil.Money.payRight _ _ _ q575 _ (HeckeWeil.Money.payLeft _ _ _ q545 _ q571)
                                         have q577 := HeckeWeil.Money.payRight _ _ _ q391 _ (HeckeWeil.Money.payLeaf 0 30760000 q176)
                                         have q578 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q577
                                         let q579 := q385 + (q519 + q389)
                                         have q580 := HeckeWeil.Money.payRight _ _ _ q575 _ (HeckeWeil.Money.payRight _ _ _ q579 _ q578)
                                         have q581 := HeckeWeil.Money.payLeaf 721946822 721946822 (R⁻¹)
                                         have q582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 360973411 1) _ q581
                                         have q583 := HeckeWeil.Money.payLeft _ _ _ q574 _ (HeckeWeil.Money.payLeft _ _ _ q375 _ q582)
                                         let q584 := q579 + q394
                                         let q585 := HeckeWeil.Money.scale 360973411 1 + HeckeWeil.Money.scale 721946822 R⁻¹ + q375
                                         have q586 := HeckeWeil.Money.payScale 360973411 2 (q585 + q574 + q584) (q575 + q584) (R⁻¹) (HeckeWeil.Money.payLeft _ _ _ q584 _ q583)
                                         have q587 := HeckeWeil.Money.payRight _ _ _ q376 _ (HeckeWeil.Money.payLeaf 0 360973411 q6)
                                         have q588 := HeckeWeil.Money.payLeft 360973411 q524 q378 q573 q6 q587
                                         have q589 := HeckeWeil.Money.payLeft _ _ _ q584 _ (HeckeWeil.Money.payRight _ _ _ q585 _ q588)
                                         have q592 := HeckeWeil.Money.payLeft _ _ _ q394 _ (@HeckeWeil.Money.payRight 30760000 q390 _ q385 q7 (@HeckeWeil.Money.payLeft 30760000 q386 q519 q389 q7
                                           (@HeckeWeil.Money.payLeaf 30760000 30760000 q7)))
                                         let q593 := q585 + (q378 + q573)
                                         have q594 := HeckeWeil.Money.payRight _ _ _ q585 _ (@HeckeWeil.Money.payRight 30760000 q573 _ q378 _ (@HeckeWeil.Money.payLeft 30760000 _ _ q572 _ (@HeckeWeil.Money.payLeaf 582330000 30760000 _)))
                                         have q595 := HeckeWeil.Money.payScale 30760000 1 (q593 + q395) (q585 + (q378 + (HeckeWeil.Money.scale 613090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q572)) + q395) (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q395 _ q594)
                                         have q596 := HeckeWeil.Money.payLeaf 123040000 30760000 (Real.log 1)
                                         have q597 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 613090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q596)
                                         have q598 := HeckeWeil.Money.payRight _ _ _ q585 _ (HeckeWeil.Money.payRight _ _ _ q378 _ q597)
                                         have q599 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q595 (HeckeWeil.Money.payLeft _ _ _ q395 _ q598)
                                         have q607 := fun (q349 : q178 ≤ q176 → q182 = q183 → q176 = q186 → q185 = q188 → Real.log ε < Real.log 1 → HeckeWeil.Money.scale 42853 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0) → Real.log (HeckeWeil.Money.NormLemma.qp 0 999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) → HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → q178 = q196 → q10 = q198 → q167 < q7) (q350 : q3 = q3 → q5 = q5 → q6 = q5 → q3 < q93 → q91 < q6 → q6 ≤ HeckeWeil.Money.scale 2 1)
                                           (q351 : q6 = q5) (q352 : 0 < q6) (q353 : q182 = q183) (q354 : q176 = q186) (q355 : q185 = q188) (q356 : Real.log ε < Real.log 1) (q357 : 0 < R⁻¹) (q358 : Real.log R ≤ Real.log 1)
                                           (q359 : HeckeWeil.Money.scale 42853 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) (q360 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q361 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (q362 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) (q363 : HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q364 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           (q365 : Real.log 1 = 0) (q366 : q178 = q196) (q367 : q5 = q5) (q368 : q3 < q93) (q369 : q3 = q3) (q370 : q10 = q198) => have q400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q396
                                           (HeckeWeil.Money.payLeft _ _ _ q395 _ q399) (HeckeWeil.Money.flipEq _ _ q369) :); have q408 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q395 _ q402) q407
                                           (HeckeWeil.Money.weakenEq _ _ q367) :); have q418 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q413 q417 (HeckeWeil.Money.flipEq _ _ q366) :); have q427 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q426
                                           (@HeckeWeil.Money.payZero 153800000 _) (HeckeWeil.Money.weakenEq _ _ q365) :); have q443 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q431 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q435 q442)
                                           (@HeckeWeil.Money.weakenEq _ _ q362) :); have q444 := (HeckeWeil.Money.stepLL _ _ _ q418 (HeckeWeil.Money.stepLL _ _ _ q427 q443) :); have q445 := (HeckeWeil.Money.stepLL _ _ _
                                           (HeckeWeil.Money.stepLL _ _ _ q400 q408) q444 :); have q460 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q456 (HeckeWeil.Money.payRight _ _ _ q450 _ q459) (@HeckeWeil.Money.flipEq _ _ q361) :);
                                           have q474 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q450 _ q462) q473 (@HeckeWeil.Money.weakenEq _ _ q360) :); have q492 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q479
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q482 q491) (HeckeWeil.Money.weakenEq _ _ q355) :); have q505 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q497 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q501 q504)
                                           (HeckeWeil.Money.weakenEq _ _ q354) :); have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q496 _ q509) q514 (HeckeWeil.Money.weakenEq _ _ q353) :);
                                           have q516 := (HeckeWeil.Money.stepLL _ _ _ q492 (HeckeWeil.Money.stepLL _ _ _ q505 q515) :); have q517 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q460 q474) q516 :);
                                           have q523 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q521 _ q518) (HeckeWeil.Money.payLeft _ _ _ q521 _ q522) (HeckeWeil.Money.weakenEq _ _ q351) :);
                                           have q530 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q521 _ q526) q529 q368 :); have q535 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 52081 6931 _ _ _
                                           (HeckeWeil.Money.payLeft _ _ _ q521 _ q528)) q534 q364 :); have q553 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q546 _ q549)
                                           (HeckeWeil.Money.payLeft _ _ _ q546 _ q552) q358 :); have q554 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q541 q547 q359) q553 :);
                                           have q555 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q523 q530) (HeckeWeil.Money.stepTL _ _ _ q535 q554) :); have q559 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@HeckeWeil.Money.payZero 360973411 _) (HeckeWeil.Money.payLeft _ _ _ q546 _ q558) q357 :); have q569 := (HeckeWeil.Money.stepTT _ _ _ q559 (HeckeWeil.Money.payLt _ _ _ _ _ _ q564 q568 q356) :);
                                           have q606 := (fun (q371 : q178 ≤ q176) => have q590 := (q349 q371 q353 q354 q355 q356 q359 q360 q361 q362 q363 q364 q365 q366 q370 :); have q591 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q586 q589
                                           (HeckeWeil.Money.protectCut _ q172 q590 q352) :); have q600 := (q350 q369 q367 q351 q368 (HeckeWeil.Money.protectCut _ q172 q590 q352) :); have q601 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                           (HeckeWeil.Money.Bridge.right q6) _ (HeckeWeil.Money.scale 2 1) _ q30 q352 q600 :); have q602 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q593 _ q592) q599 q601 :);
                                           have q603 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q576 q580 q371) (HeckeWeil.Money.stepTL _ _ _ q591 q602) :); have q604 := (HeckeWeil.Money.stepTT _ _ _ q555
                                           (HeckeWeil.Money.stepTT _ _ _ q569 q603) :); have q605 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q445 q517) q604 :); (HeckeWeil.Money.crash _ q605 :) :);
                                           (HeckeWeil.Money.refuteLe _ _ q606 :)
                                         have q623 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610347200000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 92280000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 30760000 _ _ q385 q10 (@HeckeWeil.Money.payLeft 30760000 q211 _ q379 q10
                                           (@HeckeWeil.Money.payLeaf 0 30760000 q10)))
                                         let q624 := q388 + q391
                                         let q625 := q392 + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         let q626 := q386 + q387 + q624 + q625
                                         have q627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610347200000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 92280000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 30760000 _ _ q385 _ (@HeckeWeil.Money.payRight 30760000 _ q379 q211 _
                                           (@HeckeWeil.Money.payLeaf 0 30760000 _)))
                                         have q628 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q626 _ q627)
                                         let q630 := q211 + HeckeWeil.Money.scale 0 (Real.log R)
                                         have q631 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610347200000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 92280000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q630 _ q409)
                                         have q632 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q626 _ q631)
                                         let q633 := q630 + q415
                                         have q634 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610347200000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 92280000 (Real.log 1)) + q633) _ (@HeckeWeil.Money.payLeft 30760000 _ _ q625 q178 (@HeckeWeil.Money.payLeft 30760000 _ _ q624 q178
                                           (@HeckeWeil.Money.payRight 30760000 q387 q422 q386 q178 (HeckeWeil.Money.payLeaf 30760000 30760000 q178))))
                                         have q636 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3610347200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 92280000 (Real.log 1))
                                         have q637 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1) _ q636
                                         let q638 := q386 + q422
                                         let q639 := q638 + q624
                                         have q640 := HeckeWeil.Money.payLeft _ _ _ (q639 + q625) _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q637)
                                         have q643 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610347200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0
                                           (Real.log 1)) + q633) _ (@HeckeWeil.Money.payRight 30760000 _ q625 q639 _ (@HeckeWeil.Money.payLeft 30760000 _ _ _ _ (@HeckeWeil.Money.payRight 30760000 _ _ q392 _ q428)))
                                         have q644 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3610347200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 30760000 (Real.log 1))
                                         have q645 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1) _ q644
                                         let q646 := q392 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         have q647 := HeckeWeil.Money.payLeft _ _ _ (q639 + (q646 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q645)
                                         let q648 := HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610347200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30760000 (Real.log 1)) + q633
                                         have q649 := HeckeWeil.Money.payRight _ _ _ q648 _ (@HeckeWeil.Money.payRight 30760000 _ _ q639 _ (@HeckeWeil.Money.payRight 30760000 _ _ q646 _ q437))
                                         have q650 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q647 (HeckeWeil.Money.payNeg _ _ _ _ q649)
                                         have q652 := HeckeWeil.Money.payLeaf 3610162640000 184560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q653 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log 1)) _ q652
                                         have q654 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1) _ q653
                                         let q655 := q639 + (q646 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q656 := HeckeWeil.Money.payLeft _ _ _ q655 _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q654)
                                         let q657 := HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610162640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30760000 (Real.log 1)) + q633
                                         have q658 := HeckeWeil.Money.payScale 30760000 6 (q657 + q655) (q648 + q655) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q656
                                         have q659 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q658 (@HeckeWeil.Money.payRight 30760000 q655 _ q648 _ (@HeckeWeil.Money.payRight 30760000 _ _ q639 _
                                           (@HeckeWeil.Money.payRight 30760000 _ _ q646 _ q453)))
                                         have q661 := HeckeWeil.Money.payRight _ _ _ q630 _ (HeckeWeil.Money.payRight _ _ _ q414 _ q510)
                                         have q662 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610162640000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30760000 (Real.log 1))) _ q661
                                         let q663 := q646 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         let q664 := q639 + q663
                                         have q665 := HeckeWeil.Money.payLeaf 3610162640000 61520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q666 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log 1)) _ q665
                                         have q667 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1) _ q666
                                         let q668 := q630 + q465
                                         have q669 := HeckeWeil.Money.payLeft _ _ _ q664 _ (HeckeWeil.Money.payLeft _ _ _ q668 _ q667)
                                         have q670 := HeckeWeil.Money.payScale 30760000 2 (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610162640000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30760000 (Real.log 1)) + q668 + q664) (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610224160000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30760000 (Real.log 1)) + q668 + q664) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q669
                                         have q671 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3610224160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q470
                                         have q672 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1) _ q671
                                         have q673 := HeckeWeil.Money.payLeft _ _ _ q664 _ (HeckeWeil.Money.payLeft _ _ _ q668 _ q672)
                                         let q675 := HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610224160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) + q668
                                         have q676 := HeckeWeil.Money.payRight _ _ _ q675 _ (@HeckeWeil.Money.payLeft 30760000 _ q639 q663 q185 (@HeckeWeil.Money.payRight 30760000 _ q624 q638 q185
                                           (@HeckeWeil.Money.payRight 30760000 q275 q391 q388 q185 (HeckeWeil.Money.payLeaf 0 30760000 q185))))
                                         have q677 := HeckeWeil.Money.payRight _ _ _ q675 _ (@HeckeWeil.Money.payLeft 30760000 _ _ q663 _ (@HeckeWeil.Money.payRight 30760000 _ _ q638 _
                                           (@HeckeWeil.Money.payLeft 30760000 q388 q487 q275 _ q560)))
                                         have q678 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610224160000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 30760000 q630 _ q465 _ (@HeckeWeil.Money.payRight 30760000 _ q379 q211 _
                                           (@HeckeWeil.Money.payLeaf 0 30760000 _)))
                                         let q679 := q638 + (q487 + q275)
                                         have q680 := HeckeWeil.Money.payLeft _ _ _ (q679 + q663) _ q678
                                         let q683 := q211 + q379
                                         let q684 := HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610224160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) + (q683 + q465)
                                         have q685 := HeckeWeil.Money.payRight _ _ _ q684 _ (@HeckeWeil.Money.payRight 30760000 _ q663 q679 q176 (@HeckeWeil.Money.payLeft 30760000 _ q646 _ q176
                                           (@HeckeWeil.Money.payLeft 30760000 q499 q392 _ q176 (HeckeWeil.Money.payLeaf 0 30760000 q176))))
                                         have q686 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ (HeckeWeil.Money.payRight _ _ _ q499 _ q428)
                                         have q687 := HeckeWeil.Money.payRight _ _ _ q684 _ (HeckeWeil.Money.payRight _ _ _ q679 _ q686)
                                         have q688 := HeckeWeil.Money.payRight _ _ _ q487 _ (HeckeWeil.Money.payLeaf 0 30760000 q185)
                                         let q689 := q499 + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         let q690 := q689 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         have q691 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payRight _ _ _ q638 _ q688)
                                         have q692 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q687 (HeckeWeil.Money.payRight _ _ _ q684 _ q691)
                                         have q694 := HeckeWeil.Money.payLeft _ _ _ q422 _ (HeckeWeil.Money.payLeaf 30760000 30760000 q7)
                                         let q695 := q487 + q391
                                         have q696 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payLeft _ _ _ q695 _ q694)
                                         let q697 := q683 + q385
                                         let q698 := HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610224160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) + q697
                                         have q699 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 30760000 _ _ _ _ (@HeckeWeil.Money.payRight 30760000 _ _ _ _ (@HeckeWeil.Money.payRight 30760000 _ q385 q683 _
                                           (HeckeWeil.Money.payRight _ _ _ q384 _ q510)))) (HeckeWeil.Money.payRight _ _ _ q698 _ q696)
                                         have q701 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3610224160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) _
                                           (HeckeWeil.Money.payLeaf 0 2502267685052 1)
                                         let q702 := q519 + q422
                                         let q703 := q702 + q695
                                         let q704 := q703 + q690
                                         have q705 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payLeft _ _ _ q697 _ q701)
                                         let q706 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 3610224160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) + q697 + q704
                                         have q707 := HeckeWeil.Money.payScale 361025492 6931 q706 (q698 + q704) 1 q705
                                         have q708 := HeckeWeil.Money.payLeaf 3610224160000 3610254920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q709 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61520000 (Real.log 1)) _ q708
                                         have q710 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q709
                                         have q711 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payLeft _ _ _ q697 _ q710)
                                         let q712 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 7220479080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) + q697 + q704
                                         have q713 := HeckeWeil.Money.payScale 361025492 10000 q706 q712 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q711
                                         have q714 := HeckeWeil.Money.payLeaf 3610744970000 3609734110000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q715 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61520000 (Real.log 1)) _ q714
                                         have q716 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q715
                                         have q717 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payLeft _ _ _ q697 _ q716)
                                         let q718 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 3610744970000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) + q697 + q704
                                         have q719 := HeckeWeil.Money.payScale 360973411 10000 q718 q712 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q717
                                         let q720 := HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610744970000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) + q697 + q704
                                         have q721 := HeckeWeil.Money.payScale 360973411 6932 q718 q720 1 (@HeckeWeil.Money.payLeft 2502267685052 _ _ q704 _ (@HeckeWeil.Money.payLeft 2502267685052 _ _ q697 _
                                           (@HeckeWeil.Money.payLeft 2502267685052 _ _ _ _ (HeckeWeil.Money.payLeaf 0 2502267685052 1))))
                                         have q724 := HeckeWeil.Money.payLeaf 3610316440000 428530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q725 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61520000 (Real.log 1)) _ q724
                                         have q726 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1) _ q725
                                         have q727 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payLeft _ _ _ q697 _ q726)
                                         let q728 := HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610316440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 61520000 (Real.log 1)) + q697
                                         let q729 := q728 + q704
                                         have q730 := HeckeWeil.Money.payScale 10000 42853 q729 q720 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q727
                                         let q731 := q689 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         have q732 := HeckeWeil.Money.payScale 10000 3076 q729 (q728 + (q703 + q731)) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (@HeckeWeil.Money.payRight 30760000 q704 _ q728 _
                                           (@HeckeWeil.Money.payRight 30760000 q690 _ q703 _ (@HeckeWeil.Money.payRight 30760000 _ _ q689 _ q542)))
                                         have q733 := HeckeWeil.Money.payRight _ _ _ q728 _ (@HeckeWeil.Money.payLeft 30760000 _ q703 q731 _ (@HeckeWeil.Money.payRight 30760000 q624 q695 q702 _
                                           (@HeckeWeil.Money.payLeft 30760000 q388 q487 q391 _ q560)))
                                         have q734 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3610316440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q550
                                         have q735 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1) _ q734
                                         have q736 := HeckeWeil.Money.payLeft _ _ _ (q702 + q624 + q731) _ (HeckeWeil.Money.payLeft _ _ _ q697 _ q735)
                                         let q738 := HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610316440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 92280000 (Real.log 1)) + q697
                                         have q739 := HeckeWeil.Money.payRight _ _ _ q738 _ (@HeckeWeil.Money.payLeft 30760000 _ _ q731 q178 (@HeckeWeil.Money.payLeft 30760000 _ q702 q624 q178
                                           (@HeckeWeil.Money.payRight 30760000 q387 q422 q519 q178 (HeckeWeil.Money.payLeaf 30760000 30760000 q178))))
                                         have q740 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 0 30760000 q176)
                                         have q741 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q740
                                         have q742 := HeckeWeil.Money.payRight _ _ _ (q519 + q387 + q624) _ q741
                                         have q744 := HeckeWeil.Money.payRight _ _ _ q738 _ (@HeckeWeil.Money.payLeft 30760000 _ _ q625 q7 (@HeckeWeil.Money.payLeft 30760000 _ _ q624 q7 (@HeckeWeil.Money.payLeft 30760000 q386 q519 q387 q7
                                           (HeckeWeil.Money.payLeaf 30760000 30760000 q7))))
                                         have q745 := HeckeWeil.Money.payLeaf 3610316440000 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q746 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 92280000 (Real.log 1)) _ q745
                                         have q747 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2502267685052 1) _ q746
                                         have q748 := HeckeWeil.Money.payLeft _ _ _ q626 _ (HeckeWeil.Money.payLeft _ _ _ q697 _ q747)
                                         have q749 := HeckeWeil.Money.payScale 30760000 1 (q738 + q626) (HeckeWeil.Money.scale 2502267685052 1 + (HeckeWeil.Money.scale 3610347200000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 92280000 (Real.log 1)) + q697 + q626) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q748
                                         have q750 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q749 (HeckeWeil.Money.payLeft _ _ _ q626 _ q623)
                                         have q755 := fun (q608 : q178 ≤ q176) (q609 : q182 = q183) (q610 : q176 = q186) (q611 : q185 = q188) (q612 : Real.log ε < Real.log 1) (q613 : HeckeWeil.Money.scale 42853 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) (q614 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q615 : Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 6 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (q616 : Real.log (HeckeWeil.Money.NormLemma.qp 0 999999) = Real.log 1 + -Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) (q617 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                           (q618 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q619 : Real.log 1 = 0) (q620 : q178 = q196) (q621 : q10 = q198) =>
                                           have q629 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q626 _ q623) q628 (HeckeWeil.Money.weakenEq _ _ q621) :); have q635 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q632 q634
                                           (HeckeWeil.Money.flipEq _ _ q620) :); have q641 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q640 (@HeckeWeil.Money.payZero 92280000 _) (HeckeWeil.Money.weakenEq _ _ q619) :);
                                           have q642 := (HeckeWeil.Money.stepLL _ _ _ q629 (HeckeWeil.Money.stepLL _ _ _ q635 q641) :); have q651 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q643 q650 (@HeckeWeil.Money.weakenEq _ _ q616) :);
                                           have q660 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q659 (@HeckeWeil.Money.payRight 30760000 q655 _ q657 _ (@HeckeWeil.Money.payRight 30760000 _ _ q639 _
                                           (@HeckeWeil.Money.payRight 30760000 _ _ q646 _ q457))) (@HeckeWeil.Money.flipEq _ _ q615) :); have q674 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q662)
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q670 q673) (@HeckeWeil.Money.weakenEq _ _ q614) :); have q681 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q676 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q677 q680)
                                           (HeckeWeil.Money.weakenEq _ _ q611) :); have q682 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q651 q660) (HeckeWeil.Money.stepLL _ _ _ q674 q681) :);
                                           have q693 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q685 q692 (HeckeWeil.Money.weakenEq _ _ q610) :); have q700 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 30760000 _ q684 _ q182
                                           (@HeckeWeil.Money.payRight 30760000 _ _ _ q182 (@HeckeWeil.Money.payRight 30760000 _ q465 q683 q182 q506))) q699 (HeckeWeil.Money.weakenEq _ _ q609) :); have q722 := (HeckeWeil.Money.stepTT _ _ _
                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q707 q713 q618) (HeckeWeil.Money.payLt _ _ _ _ _ _ q719 q721 q617) :); have q723 := (HeckeWeil.Money.stepLT _ _ _
                                           (HeckeWeil.Money.stepLL _ _ _ q693 q700) q722 :); have q737 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q730 q732 q613)
                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q733 q736 q612) :); have q743 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q739 (HeckeWeil.Money.payRight _ _ _ q738 _ q742) q608 :); have q754 := (fun
                                           (q622 : q7 ≤ q167) => have q751 := (HeckeWeil.Money.stepLL _ _ _ q743 (HeckeWeil.Money.payLe _ _ _ _ _ _ q744 q750 q622) :); have q752 := (HeckeWeil.Money.stepTT _ _ _ q723
                                           (HeckeWeil.Money.stepTL _ _ _ q737 q751) :); have q753 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q642 q682) q752 :); (HeckeWeil.Money.crash _ q753 :) :);
                                           (HeckeWeil.Money.refuteLe _ _ q754 :)
                                         have q763 := HeckeWeil.Money.payLeft _ _ _ q120 _ (HeckeWeil.Money.payLeaf 0 2 q4)
                                         let q764 := q48 + HeckeWeil.Money.scale 2 q3
                                         have q765 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + q764) _ q763
                                         have q766 := HeckeWeil.Money.payLeft _ _ _ q764 _ (HeckeWeil.Money.payLeaf 2 2 1)
                                         let q767 := q97 + q120
                                         have q768 := HeckeWeil.Money.payLeft 2 (HeckeWeil.Money.scale 2 1 + q764) (HeckeWeil.Money.scale 4 1 + q764) q767 1 q766
                                         have q770 := HeckeWeil.Money.payRight _ _ _ q97 _ (@HeckeWeil.Money.payRight 1 q64 _ q98 q6 (@HeckeWeil.Money.payLeaf 0 1 q6))
                                         let q771 := HeckeWeil.Money.scale 4 1 + q131
                                         have q773 := HeckeWeil.Money.payRight _ _ _ q97 _ (@HeckeWeil.Money.payRight 1 _ q99 q98 q6 (@HeckeWeil.Money.payLeaf 1 1 q6))
                                         let q774 := HeckeWeil.Money.scale 2 1 + q131
                                         have q779 := fun (q756 : q3 = q3) (q757 : q5 = q5) (q758 : q6 = q5) (q759 : q3 < q93) (q760 : q91 < q6) => have q762 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 2 _ _ _ q3 q3 q102
                                           (HeckeWeil.Money.payLeft _ _ _ q101 _ q104) (@HeckeWeil.Money.flipEq q3 q3 q756)) (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 2 _ _ _ q5 q5 q107 q110
                                           (@HeckeWeil.Money.weakenEq q5 q5 q757)) (@HeckeWeil.Money.payLe 2 _ _ _ q6 q5 (HeckeWeil.Money.payRight _ _ _ q106 _ q114) q115 (@HeckeWeil.Money.weakenEq q6 q5 q758))) :);
                                           have q769 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q106 q121 q3 q104) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q765 q768) q759 :);
                                           have q772 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ q767 _ (@HeckeWeil.Money.payRight 2 q131 q764 _ _ q95)))
                                           (HeckeWeil.Money.payRight _ _ _ q771 _ q770) q760 :); have q778 := (fun (q761 : HeckeWeil.Money.scale 2 1 < q6) => have q775 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@HeckeWeil.Money.payScale 1 2 _ _ _ (@HeckeWeil.Money.payLeft 2 _ q771 _ _ (@HeckeWeil.Money.payLeft 2 _ _ q131 _ (HeckeWeil.Money.payLeaf 2 2 1))))
                                           (HeckeWeil.Money.payRight _ _ _ q774 _ q773) q761 :); have q776 := (HeckeWeil.Money.stepTT _ _ _ q769 (HeckeWeil.Money.stepTT _ _ _ q772 q775) :); (HeckeWeil.Money.crash _
                                           (HeckeWeil.Money.stepLT _ _ _ q762 q776) :) :); (HeckeWeil.Money.refuteLt _ _ q778 :)
                                         have q780 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 999999 q174) (HeckeWeil.Money.DB.mulPP _ _ he hR)
                                         have q781 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ he hR)
                                         have q782 := HeckeWeil.Money.LogConst.powBound 1 15624 42853 3076 rfl
                                         have q783 := HeckeWeil.Money.LogConst.splitLog 999999 1 6 15624 rfl
                                         have q784 := HeckeWeil.Money.protectCut _ q607 (HeckeWeil.Money.protectCut _ q755) (HeckeWeil.Money.protectCut _ q779) (HeckeWeil.Money.DB.maxL _ _ q165) (HeckeWeil.Money.protectCut _ q36 q86)
                                           (HeckeWeil.Money.DB.mulLogP _ _ q86) (HeckeWeil.Money.DB.mulLogP _ _ q780) q781 (HeckeWeil.Money.DB.logPosLt _ _ he he') q85 (HeckeWeil.Money.DB.logPosLe _ _ hR hR') q782
                                           (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) q783 (HeckeWeil.Money.LogConst.ratLog 0 999999) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (Real.log_inv q32)
                                           (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.DB.floorB q3) (HeckeWeil.Money.NormLemma.rr q3) (Real.log_inv R)
                                         have q785 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q32) q86
                                         have q787 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 126)
                                         let q788 : ℝ := Nat.cast j.val
                                         let q789 := q788 * R
                                         let q790 := ε * q789
                                         let q791 := HeckeWeil.Money.NormLemma.qp 0 249999 * q790
                                         let q792 := HeckeWeil.Money.scale 250000 q791
                                         let q793 := HeckeWeil.Money.scale 1 q790
                                         let q795 := HeckeWeil.Money.NormLemma.qp 15 0 * q6
                                         let q796 := q795⁻¹
                                         let q797 := q796 + q791
                                         let q799 := q797 + q175
                                         let q803 := HeckeWeil.Money.scale 4 q796
                                         let q806 := HeckeWeil.Money.scale 250000 q797
                                         have q807 := HeckeWeil.Money.payLeft _ _ _ q806 _ (HeckeWeil.Money.payLeaf 0 250000 q791)
                                         let q808 := HeckeWeil.Money.scale 250000 q799
                                         let q809 := HeckeWeil.Money.scale 250000 q177
                                         let q810 := q808 + q809
                                         let q811 := HeckeWeil.Money.scale 500000 q796
                                         let q812 := HeckeWeil.Money.scale 250000 q175
                                         let q813 := q811 + (q812 + q793)
                                         have q814 := HeckeWeil.Money.payRight _ _ _ q813 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q807)
                                         let q815 := HeckeWeil.Money.scale 0 q791
                                         let q816 := q815 + q806 + q810
                                         let q817 := q813 + q816
                                         let q818 := q792 + q806
                                         have q819 := HeckeWeil.Money.payScale 1 250000 q817 (q813 + (q818 + q810)) q791 q814
                                         have q820 := HeckeWeil.Money.payRight _ _ _ q812 _ (HeckeWeil.Money.payLeaf 1 1 q790)
                                         have q821 := HeckeWeil.Money.payLeft _ _ _ q816 _ (HeckeWeil.Money.payRight _ _ _ q811 _ q820)
                                         let q822 := q812 + HeckeWeil.Money.scale 2 q790
                                         let q823 := q811 + q822
                                         have q824 := HeckeWeil.Money.payScale 1 1 q817 (q823 + q816) q790 q821
                                         have q826 := HeckeWeil.Money.payRight _ _ _ q815 _ (HeckeWeil.Money.payLeaf 0 250000 q797)
                                         have q827 := HeckeWeil.Money.payRight _ _ _ q823 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q826)
                                         let q828 := HeckeWeil.Money.scale 0 q797
                                         have q829 := HeckeWeil.Money.payLeft _ _ _ (q815 + q828 + q810) _ (@HeckeWeil.Money.payLeft 250000 q811 _ q822 q796 (@HeckeWeil.Money.payLeaf 500000 250000 q796))
                                         have q830 := HeckeWeil.Money.payLeft _ _ _ q828 _ (HeckeWeil.Money.payLeaf 0 250000 q791)
                                         have q831 := HeckeWeil.Money.payLeft 250000 (q815 + q828) (q792 + q828) q810 q791 q830
                                         let q832 := HeckeWeil.Money.scale 750000 q796
                                         let q833 := q832 + q822
                                         have q834 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q829 (HeckeWeil.Money.payRight _ _ _ q833 _ q831)
                                         have q836 := HeckeWeil.Money.payRight _ _ _ (q792 + q828) _ (@HeckeWeil.Money.payLeft 250000 _ q808 q809 q799 (@HeckeWeil.Money.payLeaf 0 250000 q799))
                                         let q837 := HeckeWeil.Money.scale 0 q799
                                         have q838 := HeckeWeil.Money.payLeft _ _ _ (q818 + (q837 + q809)) _ (@HeckeWeil.Money.payRight 250000 q822 _ q832 q175 (@HeckeWeil.Money.payLeft 250000 q812 _ _ q175
                                           (@HeckeWeil.Money.payLeaf 250000 250000 q175)))
                                         have q839 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 250000 _ _ q833 q797 (@HeckeWeil.Money.payLeft 250000 _ q818 _ q797 (@HeckeWeil.Money.payRight 250000 q828 q806 q792 q797
                                           (HeckeWeil.Money.payLeaf 0 250000 q797)))) q838
                                         let q841 := HeckeWeil.Money.scale 500000 q175 + HeckeWeil.Money.scale 2 q790
                                         let q842 := q832 + q841
                                         have q843 := HeckeWeil.Money.payRight _ _ _ q842 _ (@HeckeWeil.Money.payRight 250000 _ _ q818 q177 (@HeckeWeil.Money.payRight 250000 _ q809 q837 q177 (@HeckeWeil.Money.payLeaf 0 250000 q177)))
                                         let q844 := HeckeWeil.Money.scale 0 q177
                                         have q845 := HeckeWeil.Money.payLeft _ _ _ q844 _ (HeckeWeil.Money.payLeaf 0 250000 q799)
                                         have q846 := HeckeWeil.Money.payRight _ _ _ q842 _ (HeckeWeil.Money.payRight _ _ _ q818 _ q845)
                                         let q849 := q818 + (q808 + q844)
                                         have q850 := HeckeWeil.Money.payLeft _ _ _ q849 _ (@HeckeWeil.Money.payLeft 250000 q832 _ q841 q796 (@HeckeWeil.Money.payLeaf 750000 250000 q796))
                                         let q852 := q811 + q841
                                         have q853 := HeckeWeil.Money.payScale 125000 4 (q852 + q849) (HeckeWeil.Money.scale 1000000 q796 + q841 + q849) q796 (@HeckeWeil.Money.payLeft 500000 _ _ q849 q796
                                           (@HeckeWeil.Money.payLeft 500000 q811 _ q841 q796 (@HeckeWeil.Money.payLeaf 500000 500000 q796)))
                                         have q854 := HeckeWeil.Money.payRight _ _ _ q852 _ (@HeckeWeil.Money.payRight 125000 _ _ q818 q177 (@HeckeWeil.Money.payRight 125000 q844 _ q808 q177 (@HeckeWeil.Money.payLeaf 0 125000 q177)))
                                         let q856 := q818 + (q808 + HeckeWeil.Money.scale 125000 q177)
                                         have q857 := HeckeWeil.Money.payLeft _ _ _ q856 _ (@HeckeWeil.Money.payRight 1 _ q841 q811 q790 (@HeckeWeil.Money.payRight 1 q793 _ _ q790 (HeckeWeil.Money.payLeaf 1 1 q790)))
                                         let q858 := q811 + (HeckeWeil.Money.scale 500000 q175 + q793) + q856
                                         have q860 := HeckeWeil.Money.payLeft _ _ _ q856 _ (@HeckeWeil.Money.payRight 250000 _ _ q811 q175 (@HeckeWeil.Money.payLeft 250000 q812 _ q793 q175 (@HeckeWeil.Money.payLeaf 250000 250000 q175)))
                                         have q861 := HeckeWeil.Money.payScale 125000 2 (q813 + q856) q858 q175 q860
                                         have q862 := HeckeWeil.Money.payRight _ _ _ q813 _ (@HeckeWeil.Money.payRight 125000 _ q810 q818 q177 (@HeckeWeil.Money.payRight 125000 _ q809 q808 q177
                                           (@HeckeWeil.Money.payLeaf 125000 125000 q177)))
                                         have q866 := fun (q786 : q792 = q793) (q794 : q797 = q797) (q798 : q799 = q799) (q800 : q177 < q799) (q801 : 0 < q796) (q802 : q803 ≤ q177) (q804 : q790 ≤ 0) =>
                                           have q825 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q819 q824 (HeckeWeil.Money.weakenEq _ _ q786) :); have q835 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q827 q834 (HeckeWeil.Money.weakenEq _ _ q794) :);
                                           have q840 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q833 _ q836) q839 (HeckeWeil.Money.weakenEq _ _ q798) :); have q847 := (HeckeWeil.Money.stepLT _ _ _ q840
                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q843 q846 q800) :); have q848 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q825 q835) q847 :); have q851 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (HeckeWeil.Money.payZero 250000 (q842 + q849)) q850 q801 :); have q855 := (HeckeWeil.Money.stepTL _ _ _ q851 (HeckeWeil.Money.payLe _ _ _ _ _ _ q853 q854 q802) :);
                                           have q859 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q857 (HeckeWeil.Money.payZero 1 q858) q804 :); have q865 := (fun (q805 : HeckeWeil.Money.scale 2 q175 ≤ q177) =>
                                           have q863 := (HeckeWeil.Money.stepLL _ _ _ q859 (HeckeWeil.Money.payLe _ _ _ _ _ _ q861 q862 q805) :); have q864 := (HeckeWeil.Money.stepTT _ _ _ q848 (HeckeWeil.Money.stepTL _ _ _ q855 q863) :);
                                           (HeckeWeil.Money.crash _ q864 :) :); (HeckeWeil.Money.refuteLe _ _ q865 :)
                                         have q867 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 R) (HeckeWeil.Money.NormLemma.ti1' (R⁻¹))
                                         have q868 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q867)
                                         have q869 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil (1 / R)) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q868)
                                         have q870 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q869 (HeckeWeil.Money.NormLemma.rr 0)
                                         have q871 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil (1 / R)) q870
                                         have q872 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 15) q871
                                         have q873 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q872)
                                         have q874 := HeckeWeil.Money.NormLemma.tr _ _ _ q873 (HeckeWeil.Money.NormLemma.ti1' q796)
                                         have q875 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q874
                                         have q876 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have q877 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
                                         have q878 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
                                         have q879 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                                         have q880 := HeckeWeil.Money.NormLemma.tr _ _ _ q877 (HeckeWeil.Money.NormLemma.tr _ _ _ q878 q879)
                                         have q881 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q880
                                         have q882 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q881) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
                                         have q883 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q174) q882
                                         have q884 := HeckeWeil.Money.NormLemma.ticomm q174 (HeckeWeil.Money.NormLemma.qp 0 999999)
                                         have q885 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q174 (10 ^ 6)) (HeckeWeil.Money.NormLemma.tr _ _ _ q883 q884)
                                         have q886 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q885
                                         have q887 := HeckeWeil.Money.NormLemma.tr _ _ _ q886 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q174) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q174 q174
                                           (@HeckeWeil.Money.NormLemma.qp_mul 3 0 0 999999 0 249999 rfl) (HeckeWeil.Money.NormLemma.rr q174)))
                                         have q888 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q788) q887
                                         have q889 := HeckeWeil.Money.NormLemma.ticomm q788 (HeckeWeil.Money.NormLemma.qp 0 249999 * q174)
                                         have q890 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 0 249999) q174 q788
                                         have q891 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 0 249999)
                                         have q892 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr ε) (HeckeWeil.Money.NormLemma.ticomm R q788)
                                         have q893 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.tiass ε R q788) q892
                                         have q894 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q891 q893
                                         have q895 := HeckeWeil.Money.NormLemma.tr _ _ _ q889 (HeckeWeil.Money.NormLemma.tr _ _ _ q890 q894)
                                         have q896 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q875 (HeckeWeil.Money.NormLemma.tr _ _ _ q888 q895)
                                         have q897 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q896 q885
                                         have q898 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q177 (HeckeWeil.Money.NormLemma.rr 1) (@HeckeWeil.Money.NormLemma.co _ _ q32
                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q6 (HeckeWeil.Money.NormLemma.qp_nat 3) q871))) (HeckeWeil.Money.NormLemma.ti1' q177)
                                         have q899 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q898
                                         have q900 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                         have q901 := HeckeWeil.Money.Translate.r_le (1 / (16 * Nat.cast ⌈1 / R⌉₊) + q788 * (4 * buffer ε R) + buffer ε R) _ _ _ q897 q899
                                         have q903 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 15 0 q6) (HeckeWeil.Money.protectCut _ q36 q86)
                                         have q904 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q795) q903
                                         let q906 := Real.log q796
                                         let q907 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q906
                                         have q912 := fun (q905 : q907 ≤ q178) (q908 : 0 < q177) => have q911 := (fun (q909 : q177 < q803) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q177 q178
                                           (HeckeWeil.Money.Bridge.right q177) _ q803 q907 (@HeckeWeil.Money.Bridge.dyadic _ q796 q906 (@HeckeWeil.Money.Bridge.right q796) 2) q908 q909) q905 :); (HeckeWeil.Money.refuteLt _ _ q911 :)
                                         let q914 := Real.log q795
                                         have q921 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 1 1 q182)
                                         have q922 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q921
                                         let q923 := HeckeWeil.Money.scale 1 q178
                                         let q924 := q8 + q923
                                         let q925 := HeckeWeil.Money.scale 1 q914
                                         let q926 := q925 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + HeckeWeil.Money.scale 1 q906)
                                         have q927 := HeckeWeil.Money.payLeft _ _ _ (q924 + q926) _ q922
                                         have q928 := HeckeWeil.Money.payLeft _ _ _ q926 _ (@HeckeWeil.Money.payRight 1 q923 _ q8 q178 (@HeckeWeil.Money.payLeaf 1 1 q178))
                                         let q929 := HeckeWeil.Money.scale 2 q182
                                         let q930 := q929 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         let q931 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q930
                                         have q933 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 0 1 q906)
                                         let q934 := HeckeWeil.Money.scale 2 q178
                                         let q935 := q8 + q934
                                         have q936 := HeckeWeil.Money.payRight _ _ _ q935 _ (HeckeWeil.Money.payRight _ _ _ q925 _ q933)
                                         let q937 := HeckeWeil.Money.scale 0 q906
                                         let q938 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q937
                                         have q939 := HeckeWeil.Money.payLeft _ _ _ q938 _ (HeckeWeil.Money.payLeaf 0 1 q914)
                                         have q940 := HeckeWeil.Money.payRight _ _ _ q931 _ (HeckeWeil.Money.payRight _ _ _ q935 _ q939)
                                         have q942 := HeckeWeil.Money.payLeaf 0 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q943 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q942
                                         let q944 := HeckeWeil.Money.scale 0 q914
                                         let q945 := q935 + (q944 + q938)
                                         have q946 := HeckeWeil.Money.payLeft _ _ _ q945 _ (HeckeWeil.Money.payLeft _ _ _ q930 _ q943)
                                         let q947 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q930
                                         have q948 := HeckeWeil.Money.payScale 1 4 (q947 + q945) (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q930 + q945) (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) q946
                                         have q949 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q948 (@HeckeWeil.Money.payLeft 1 _ q931 q945 _ (@HeckeWeil.Money.payLeft 1 _ _ q930 _ (@HeckeWeil.Money.payRight 1 _ _ _ _
                                           (HeckeWeil.Money.payLeaf 0 1 (Real.log 1)))))
                                         have q950 := HeckeWeil.Money.payRight _ _ _ q935 _ (@HeckeWeil.Money.payRight 1 q938 _ q944 _ (@HeckeWeil.Money.payLeft 1 _ _ q937 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                         have q953 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have q954 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) _
                                           (HeckeWeil.Money.payRight _ _ _ q929 _ q953)
                                         let q955 := q944 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q937)
                                         let q956 := q935 + q955
                                         have q957 := HeckeWeil.Money.payLeaf 0 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q958 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q957
                                         let q959 := q929 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         have q960 := HeckeWeil.Money.payLeft _ _ _ q956 _ (HeckeWeil.Money.payLeft _ _ _ q959 _ q958)
                                         have q961 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q959 + q956) (HeckeWeil.Money.scale 2
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q959 + q956) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q960
                                         have q962 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q961 (@HeckeWeil.Money.payLeft 1 _ _ q956 _ (@HeckeWeil.Money.payLeft 1 _ _ q959 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1
                                           (Real.log 1)))))
                                         have q964 := HeckeWeil.Money.payLeft _ _ _ q955 _ (@HeckeWeil.Money.payLeft 1 q8 _ q934 q7 (@HeckeWeil.Money.payLeaf 1 1 q7))
                                         let q965 := HeckeWeil.Money.scale 1 q182 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                         let q966 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q965
                                         have q967 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q956 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ q953)))
                                           (HeckeWeil.Money.payRight _ _ _ q966 _ q964)
                                         have q969 := HeckeWeil.Money.payRight _ _ _ q8 _ (HeckeWeil.Money.payLeaf 1 1 q178)
                                         let q970 := q925 + q938
                                         have q971 := HeckeWeil.Money.payRight _ _ _ q966 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q969)
                                         have q972 := HeckeWeil.Money.payLeaf 2 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q973 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ q972
                                         let q974 := q924 + q970
                                         have q975 := HeckeWeil.Money.payLeft _ _ _ q974 _ (HeckeWeil.Money.payLeft _ _ _ q965 _ q973)
                                         let q976 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q965
                                         have q977 := HeckeWeil.Money.payScale 1 2 (q966 + q974) (q976 + q974) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q975
                                         have q978 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q977 (@HeckeWeil.Money.payRight 1 q974 _ q976 q906 (@HeckeWeil.Money.payRight 1 q970 q926 q924 q906 (HeckeWeil.Money.payRight _ _ _ q925 _ q933)))
                                         have q983 := fun (q913 : q914 = Real.log (HeckeWeil.Money.NormLemma.qp 15 0) + q7) (q915 : q182 = q183) (q916 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q917 : Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
                                           (q918 : q906 = -q914) (q919 : q178 = q196) => have q932 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q927) (HeckeWeil.Money.payRight _ _ _ q931 _ q928)
                                           (HeckeWeil.Money.flipEq _ _ q919) :); have q941 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q931 _ q936) (HeckeWeil.Money.payNeg _ _ _ _ q940)
                                           (@HeckeWeil.Money.weakenEq q906 _ q918) :); have q951 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q949 (HeckeWeil.Money.payRight _ _ _ q947 _ q950) (@HeckeWeil.Money.flipEq _ _ q917) :);
                                           have q952 := (HeckeWeil.Money.stepLL _ _ _ q932 (HeckeWeil.Money.stepLL _ _ _ q941 q951) :); have q963 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q956 _ q954) q962
                                           (@HeckeWeil.Money.weakenEq _ _ q916) :); have q968 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q956 q182 (@HeckeWeil.Money.payRight 1 _ q959 _ q182
                                           (@HeckeWeil.Money.payLeft 1 _ q929 _ q182 (HeckeWeil.Money.payLeaf 1 1 q182)))) q967 (HeckeWeil.Money.weakenEq _ _ q915) :); have q982 := (fun (q920 : q178 < q907) =>
                                           have q979 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ q914 (@HeckeWeil.Money.payPlus 1 _ _ _ _ q7 (@HeckeWeil.Money.payRight 1 q945 q956 q966 _ q950)
                                           (HeckeWeil.Money.payRight _ _ _ q966 _ q964)) (@HeckeWeil.Money.payRight 1 q945 _ q966 q914 (HeckeWeil.Money.payRight _ _ _ q935 _ q939)) (@HeckeWeil.Money.flipEq q914 _ q913))
                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q971 q978 q920) :); have q980 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q963 q968) q979 :); (HeckeWeil.Money.crash _
                                           (HeckeWeil.Money.stepLT _ _ _ q952 q980) :) :); (HeckeWeil.Money.refuteLt _ _ q982 :)
                                         have q984 := HeckeWeil.Money.protectCut _ q983 (HeckeWeil.Money.DB.mulLogP _ _ q903) (HeckeWeil.Money.DB.mulLogP _ _ q86) (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                           (HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl) (Real.log_inv q795) (Real.log_inv q32)
                                         let q986 := Real.log q788
                                         let q987 := HeckeWeil.Money.NormLemma.qp 127 0 * ε⁻¹
                                         let q988 := Real.log q987
                                         let q989 := Real.log q791
                                         let q990 := Real.log q790
                                         let q991 := Real.log (HeckeWeil.Money.NormLemma.qp 0 249999) + q990
                                         let q992 := Real.log q789
                                         let q993 := q986 + Real.log R
                                         let q994 := Real.log ε + q992
                                         let q995 := Real.log ε⁻¹
                                         let q996 := Real.log (HeckeWeil.Money.NormLemma.qp 127 0) + q995
                                         let q997 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q989
                                         let q999 := HeckeWeil.Money.scale 2 q791
                                         let q1000 := HeckeWeil.Money.scale 4 q175
                                         have q1037 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                                         let q1038 := q21 + q934
                                         let q1039 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + HeckeWeil.Money.scale 1 q992
                                         let q1040 := HeckeWeil.Money.scale 1 q986
                                         let q1041 := HeckeWeil.Money.scale 1 q990
                                         let q1042 := q1040 + q1041
                                         let q1043 := q1039 + q1042
                                         have q1044 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (HeckeWeil.Money.payLeft _ _ _ q1038 _ q1037)
                                         let q1045 := HeckeWeil.Money.scale 1 q989
                                         let q1046 := HeckeWeil.Money.scale 1 (Real.log ε) + q1045
                                         let q1047 := HeckeWeil.Money.scale 1 q185
                                         let q1048 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1047
                                         let q1049 := q1046 + q1048
                                         let q1050 := HeckeWeil.Money.scale 2 q176
                                         let q1051 := q1050 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         let q1052 := q1051 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q1053 := HeckeWeil.Money.payLeft _ _ _ (q1049 + q1052) _ q1044
                                         have q1054 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))
                                         have q1055 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1054
                                         have q1056 := HeckeWeil.Money.payRight _ _ _ q1049 _ (HeckeWeil.Money.payRight _ _ _ q1051 _ q1055)
                                         let q1057 := HeckeWeil.Money.scale 8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q1038
                                         let q1058 := q1057 + q1043
                                         have q1059 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1058 _ q1056)
                                         have q1060 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))
                                         have q1061 := HeckeWeil.Money.payRight _ _ _ q1046 _ (HeckeWeil.Money.payLeft _ _ _ q1047 _ q1060)
                                         let q1062 := HeckeWeil.Money.scale 8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q1038 + q1043
                                         have q1063 := HeckeWeil.Money.payRight _ _ _ q1062 _ (HeckeWeil.Money.payLeft _ _ _ q1052 _ q1061)
                                         have q1065 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         have q1066 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ (HeckeWeil.Money.payRight _ _ _ q1050 _ q1065)
                                         let q1067 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1047
                                         let q1068 := q1046 + q1067
                                         have q1069 := HeckeWeil.Money.payRight _ _ _ q1062 _ (HeckeWeil.Money.payRight _ _ _ q1068 _ q1066)
                                         have q1070 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
                                         have q1071 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1070
                                         have q1072 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q1071
                                         let q1073 := q1050 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         have q1074 := HeckeWeil.Money.payRight _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1072)
                                         have q1075 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1058 _ q1074)
                                         have q1076 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q1062 q1058 _ _ q1044) q1075
                                         have q1078 := HeckeWeil.Money.payLeaf 2 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1079 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q1078
                                         have q1080 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (HeckeWeil.Money.payLeft _ _ _ q1038 _ q1079)
                                         let q1081 := q1068 + (q1073 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))
                                         let q1082 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q1038
                                         let q1083 := q1082 + q1043
                                         have q1084 := HeckeWeil.Money.payScale 1 6 (q1083 + q1081) (q1058 + q1081) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1081 _ q1080)
                                         have q1085 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
                                         have q1086 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q1085
                                         have q1087 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q1086
                                         have q1088 := HeckeWeil.Money.payRight _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1087)
                                         have q1089 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1084 (HeckeWeil.Money.payRight _ _ _ q1058 _ q1088)
                                         have q1090 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1070
                                         have q1091 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q1090
                                         have q1092 := HeckeWeil.Money.payRight _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1091)
                                         have q1095 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1054
                                         have q1096 := HeckeWeil.Money.payRight _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1095)
                                         have q1097 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q1085
                                         have q1098 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q1097
                                         have q1099 := HeckeWeil.Money.payRight _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1098)
                                         let q1100 := q1073 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q1101 := q1068 + q1100
                                         let q1102 := q1083 + q1101
                                         have q1103 := HeckeWeil.Money.payScale 1 1 (q1083 + (q1068 + (q1073 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))))) q1102 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
                                           (HeckeWeil.Money.payRight _ _ _ q1083 _ q1099)
                                         have q1104 := HeckeWeil.Money.payRight _ _ _ q1082 _ (@HeckeWeil.Money.payLeft 1 q1039 _ q1042 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                         have q1105 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1103 (HeckeWeil.Money.payLeft _ _ _ q1101 _ q1104)
                                         have q1107 := HeckeWeil.Money.payLeaf 2 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q1107
                                         have q1109 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (HeckeWeil.Money.payLeft _ _ _ q1038 _ q1108)
                                         have q1110 := HeckeWeil.Money.payScale 1 4 q1102 (HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q1038 + q1043 + q1101) (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1101 _ q1109)
                                         have q1111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 2 1 (Real.log 1))
                                         have q1112 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (HeckeWeil.Money.payLeft _ _ _ q1038 _ q1111)
                                         have q1113 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1110 (HeckeWeil.Money.payLeft _ _ _ q1101 _ q1112)
                                         have q1115 := HeckeWeil.Money.payLeft _ _ _ q1100 _ (@HeckeWeil.Money.payRight 1 _ q1067 q1046 q185 (@HeckeWeil.Money.payRight 1 q275 q1047 _ q185 (@HeckeWeil.Money.payLeaf 0 1 q185)))
                                         let q1116 := HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1) + q1038
                                         let q1117 := q1116 + q1043
                                         have q1118 := HeckeWeil.Money.payLeft _ _ _ q1045 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log ε))
                                         let q1119 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q275
                                         have q1120 := HeckeWeil.Money.payLeft _ _ _ q1100 _ (HeckeWeil.Money.payLeft _ _ _ q1119 _ q1118)
                                         let q1121 := HeckeWeil.Money.scale 2 (Real.log ε) + q1045
                                         let q1122 := q1121 + q1119
                                         have q1123 := HeckeWeil.Money.payLeft _ _ _ (q1122 + q1100) _ (@HeckeWeil.Money.payLeft 1 q1116 _ q1043 _ (@HeckeWeil.Money.payRight 1 q1038 _ _ _ (@HeckeWeil.Money.payLeft 1 q21 _ q934 _
                                           (HeckeWeil.Money.payLeaf 1 1 (Real.log R)))))
                                         have q1124 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1117 _ q1120) q1123
                                         have q1126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 1 1 q176)
                                         have q1127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q1126
                                         let q1128 := HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1) + (HeckeWeil.Money.scale 2 (Real.log R) + q934)
                                         let q1129 := q1128 + q1043
                                         have q1130 := HeckeWeil.Money.payRight _ _ _ q1129 _ (HeckeWeil.Money.payRight _ _ _ q1122 _ q1127)
                                         let q1131 := HeckeWeil.Money.scale 1 q176
                                         have q1132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ (HeckeWeil.Money.payRight _ _ _ q1131 _ q1065)
                                         have q1133 := HeckeWeil.Money.payRight _ _ _ q1129 _ (HeckeWeil.Money.payRight _ _ _ q1122 _ q1132)
                                         have q1134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ (HeckeWeil.Money.payLeaf 0 1 q185)
                                         let q1135 := q1131 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q1136 := HeckeWeil.Money.payLeft _ _ _ q1135 _ (HeckeWeil.Money.payRight _ _ _ q1121 _ q1134)
                                         have q1137 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1133 (HeckeWeil.Money.payRight _ _ _ q1129 _ q1136)
                                         have q1140 := HeckeWeil.Money.payRight _ _ _ q1128 _ (@HeckeWeil.Money.payLeft 1 _ q1039 q1042 q992 (@HeckeWeil.Money.payRight 1 _ _ _ q992 (@HeckeWeil.Money.payLeaf 0 1 q992)))
                                         have q1141 := HeckeWeil.Money.payLeft _ _ _ (q1121 + q1067 + q1135) _ q1140
                                         have q1142 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 q1068 _ q1135 _ (@HeckeWeil.Money.payLeft 1 q1046 q1121 q1067 _ q1118))) q1141
                                         have q1143 := HeckeWeil.Money.payRight _ _ _ q1040 _ (HeckeWeil.Money.payLeaf 1 1 q990)
                                         let q1144 := HeckeWeil.Money.scale 0 q992
                                         let q1145 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q1144
                                         have q1146 := HeckeWeil.Money.payRight _ _ _ q1128 _ (HeckeWeil.Money.payRight _ _ _ q1145 _ q1143)
                                         let q1147 := q1068 + q1135
                                         let q1150 := HeckeWeil.Money.scale 2 q990
                                         have q1151 := HeckeWeil.Money.payLeft _ _ _ q1150 _ (HeckeWeil.Money.payLeaf 0 1 q986)
                                         have q1152 := HeckeWeil.Money.payRight _ _ _ q1116 _ (HeckeWeil.Money.payRight _ _ _ q1145 _ q1151)
                                         have q1153 := HeckeWeil.Money.payLeft _ _ _ q934 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log R))
                                         have q1154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1)) _ q1153
                                         have q1155 := HeckeWeil.Money.payLeft _ _ _ (q1145 + (q1040 + q1150)) _ q1154
                                         have q1156 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1147 _ q1152) (HeckeWeil.Money.payLeft _ _ _ q1147 _ q1155)
                                         have q1157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 0 1 q992)
                                         let q1158 := HeckeWeil.Money.scale 0 q986
                                         have q1159 := HeckeWeil.Money.payLeft _ _ _ (q1158 + q1150) _ q1157
                                         have q1160 := HeckeWeil.Money.payLeft _ _ _ q1147 _ (HeckeWeil.Money.payRight _ _ _ q1116 _ q1159)
                                         have q1166 := fun (q1161 : 0 < q790) (q1162 : 0 ≤ ε) => have q1165 := (fun (q1163 : q789 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1162 q1163) q1161 :);
                                           (HeckeWeil.Money.refuteLe _ _ q1165 :)
                                         have q1169 := HeckeWeil.Money.payRight _ _ _ q1158 _ (HeckeWeil.Money.payLeaf 1 1 q990)
                                         have q1170 := HeckeWeil.Money.payRight 1 (q1158 + q1041) (q1158 + q1150) q1039 q990 q1169
                                         have q1171 := HeckeWeil.Money.payLeft _ _ _ q1147 _ (HeckeWeil.Money.payRight _ _ _ q1116 _ q1170)
                                         have q1172 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q1147 _ _ (@HeckeWeil.Money.payLeft 1 q1049 q1068 q1135 _ q1061)) q1171
                                         have q1173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log ε)) _ (HeckeWeil.Money.payLeaf 1 1 q989)
                                         have q1174 := HeckeWeil.Money.payLeft _ _ _ q1135 _ (HeckeWeil.Money.payLeft _ _ _ q1048 _ q1173)
                                         let q1175 := q1039 + (q1158 + q1041)
                                         let q1176 := q1116 + q1175
                                         have q1181 := HeckeWeil.Money.payLeaf 5 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 (Real.log 1)) _ q1181
                                         have q1183 := HeckeWeil.Money.payLeft _ _ _ q1175 _ (HeckeWeil.Money.payLeft _ _ _ q1038 _ q1182)
                                         let q1184 := q1049 + q1135
                                         have q1185 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1) + q1038 + q1175 + q1184) (q1176 + q1184)
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1184 _ q1183)
                                         have q1186 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1185 (HeckeWeil.Money.payRight _ _ _ q1176 _ q1174)
                                         have q1187 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payLeaf 2 1 q178)
                                         have q1188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1)) _ q1187
                                         have q1189 := HeckeWeil.Money.payLeft _ _ _ q1184 _ (HeckeWeil.Money.payLeft _ _ _ q1175 _ q1188)
                                         have q1195 := fun (q1190 : 0 < q789) (q1191 : 0 ≤ R) => have q1194 := (fun (q1192 : q788 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1192 q1191) q1190 :);
                                           (HeckeWeil.Money.refuteLe _ _ q1194 :)
                                         have q1200 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payLeaf 1 2 q178)
                                         have q1201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1)) _ q1200
                                         have q1202 := HeckeWeil.Money.payLeft _ _ _ q1184 _ (HeckeWeil.Money.payLeft _ _ _ q1175 _ q1201)
                                         have q1203 := HeckeWeil.Money.payLeaf 5 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1204 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 (Real.log 1)) _ q1203
                                         let q1205 := q21 + q923
                                         have q1206 := HeckeWeil.Money.payLeft _ _ _ q1175 _ (HeckeWeil.Money.payLeft _ _ _ q1205 _ q1204)
                                         let q1207 := HeckeWeil.Money.scale 9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1) + q1205 + q1175
                                         have q1208 := HeckeWeil.Money.payScale 2 2 (HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1) + q1205 + q1175 + q1184) (q1207 + q1184)
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1184 _ q1206)
                                         have q1209 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 1 2 q176)
                                         have q1210 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q1209
                                         have q1211 := HeckeWeil.Money.payRight _ _ _ q1207 _ (HeckeWeil.Money.payRight _ _ _ q1049 _ q1210)
                                         have q1217 := fun (q1212 : q997 ≤ q178) (q1213 : 0 < q177) => have q1216 := (fun (q1214 : q177 < q999) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q177 q178
                                           (HeckeWeil.Money.Bridge.right q177) _ q999 q997 (@HeckeWeil.Money.Bridge.dyadic _ q791 q989 (@HeckeWeil.Money.Bridge.right q791) 1) q1213 q1214) q1212 :); (HeckeWeil.Money.refuteLt _ _ q1216 :)
                                         have q1221 := HeckeWeil.Money.payLeaf 8 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 (Real.log 1)) _ q1221
                                         have q1223 := HeckeWeil.Money.payLeft _ _ _ q1175 _ (HeckeWeil.Money.payLeft _ _ _ q1205 _ q1222)
                                         let q1224 := q1049 + (q1051 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))
                                         have q1225 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1) + q1205 + q1175 + q1224) (q1207 + q1224)
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1224 _ q1223)
                                         have q1226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 2 1 q176)
                                         have q1227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 1 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q1226
                                         have q1228 := HeckeWeil.Money.payRight _ _ _ q1207 _ (HeckeWeil.Money.payRight _ _ _ q1049 _ q1227)
                                         have q1229 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payLeaf 1 1 q178)
                                         have q1230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3 (Real.log 1)) _ q1229
                                         have q1231 := HeckeWeil.Money.payLeft _ _ _ q1224 _ (HeckeWeil.Money.payLeft _ _ _ q1175 _ q1230)
                                         have q1232 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q788)
                                         have q1236 := HeckeWeil.Money.payLeft _ _ _ q1224 _ (@HeckeWeil.Money.payLeft 1 q1057 _ q1175 _ (@HeckeWeil.Money.payLeft 1 _ _ q1038 _ (@HeckeWeil.Money.payRight 1 _ _ _ _
                                           (HeckeWeil.Money.payLeaf 2 1 (Real.log 1)))))
                                         have q1237 := HeckeWeil.Money.payRight _ _ _ q1057 _ (@HeckeWeil.Money.payRight 1 _ q1042 q1039 q986 (@HeckeWeil.Money.payLeft 1 q1158 q1040 q1041 q986 (HeckeWeil.Money.payLeaf 0 1 q986)))
                                         have q1242 := fun (q985 : q986 < q988 → q989 = q991 → q992 = q993 → q990 = q994 → q6 = q5 → 0 < q6 → q182 = q183 → q988 = q996 → 0 < R⁻¹ → Real.log R ≤ Real.log 1 → HeckeWeil.Money.scale 42853
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15 0) → Real.log (HeckeWeil.Money.NormLemma.qp 127 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 249999 0) → HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → q995 = -Real.log ε → q178 = q196 → q5 = q5 → q3 < q93 → q3 = q3 → q10 = q198 → q997 ≤ q178)
                                           (q998 : q797 = q797 → q799 = q799 → q177 < q799 → q803 ≤ q177 → q999 ≤ q177 → q177 < q1000)
                                           (q1001 : Real.log 1 ≤ q986 → q997 ≤ q178 → q989 = q991 → q992 = q993 → q990 = q994 → q176 = q186 → q185 = q188 → Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15 0) → Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0) → Real.log (HeckeWeil.Money.NormLemma.qp 0 999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) → Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 249999 0) → HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q180 < q178)
                                           (q1002 : q788 < q987) (q1003 : q6 = q5) (q1004 : q803 ≤ q177) (q1005 : 0 < q177) (q1006 : 0 < q6) (q1007 : q182 = q183) (q1008 : q988 = q996) (q1009 : q176 = q186) (q1010 : q185 = q188)
                                           (q1011 : 0 ≤ ε) (q1012 : 0 < R⁻¹) (q1013 : 0 ≤ R) (q1014 : Real.log R ≤ Real.log 1) (q1015 : HeckeWeil.Money.scale 42853 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) (q1016 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
                                           (q1017 : Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1018 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) (q1019 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (q1020 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 127 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1021 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) (q1022 : Real.log (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) (q1023 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                           (q1024 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1025 : Real.log 1 = 0) (q1026 : q177 < q799) (q1027 : q995 = -Real.log ε)
                                           (q1028 : q799 = q799) (q1029 : q797 = q797) (q1030 : q178 = q196) (q1031 : q5 = q5) (q1032 : q3 < q93) (q1033 : q3 = q3) (q1034 : q10 = q198) (q1035 : @LT.lt ℝ _ 0 1) =>
                                           have q1064 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1053 q1059) q1063 (@HeckeWeil.Money.flipEq _ _ q1022) :);
                                           have q1077 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1069 q1076 (@HeckeWeil.Money.weakenEq _ _ q1021) :); have q1093 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1089
                                           (HeckeWeil.Money.payRight _ _ _ q1083 _ q1092) (@HeckeWeil.Money.flipEq _ _ q1019) :); have q1094 := (HeckeWeil.Money.stepLL _ _ _ q1064 (HeckeWeil.Money.stepLL _ _ _ q1077 q1093) :);
                                           have q1106 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1083 _ q1096) q1105 (@HeckeWeil.Money.weakenEq _ _ q1018) :); have q1114 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payLeft _ _ _ q1101 _ q1104) q1113 (@HeckeWeil.Money.weakenEq _ _ q1017) :); have q1125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1117 _ q1115) q1124
                                           (HeckeWeil.Money.weakenEq _ _ q1010) :); have q1138 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1130 q1137 (HeckeWeil.Money.weakenEq _ _ q1009) :); have q1139 := (HeckeWeil.Money.stepLL _ _ _
                                           (HeckeWeil.Money.stepLL _ _ _ q1106 q1114) (HeckeWeil.Money.stepLL _ _ _ q1125 q1138) :); have q1241 := (fun (q1036 : 0 < q790) => have q1148 := (HeckeWeil.Money.flipEq _ _
                                           (HeckeWeil.Money.DB.mulLogP _ _ q1036) :); have q1149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1142 (HeckeWeil.Money.payLeft _ _ _ q1147 _ q1146) q1148 :);
                                           have q1167 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q1166 q1036 q1011) :); have q1168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1156 q1160
                                           (HeckeWeil.Money.flipEq _ _ q1167) :); have q1177 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 249999 q790) q1036 :); have q1178 := (HeckeWeil.Money.flipEq _ _
                                           (HeckeWeil.Money.DB.mulLogP _ _ q1177) :); have q1179 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1172 (HeckeWeil.Money.payRight _ _ _ q1176 _ q1174) q1178 :);
                                           have q1180 := (HeckeWeil.Money.stepLL _ _ _ q1149 (HeckeWeil.Money.stepLL _ _ _ q1168 q1179) :); have q1196 := (HeckeWeil.Money.protectCut _ q1195
                                           (HeckeWeil.Money.protectCut _ q1166 q1036 q1011) q1013 :); have q1197 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q788) _ _ _
                                           (HeckeWeil.Money.Bridge.right q987) q1196 q1002 :); have q1198 := (q985 q1197 (HeckeWeil.Money.DB.mulLogP _ _ q1177) q1167
                                           (HeckeWeil.Money.DB.mulLogP _ _ q1036) q1003 q1006 q1007 q1008 q1012 q1014 q1015 q1016 q1017 q1018 q1020 q1022 q1023 q1024 q1025 q1027 q1030 q1031 q1032 q1033 q1034 :);
                                           have q1199 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1186 q1189 q1198 :); have q1218 := (q998 q1029 q1028 q1026 q1004 (HeckeWeil.Money.protectCut _ q1217 q1198 q1005) :);
                                           have q1219 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q177) _ q1000 _ (@HeckeWeil.Money.Bridge.dyadic _ q175 q176 (@HeckeWeil.Money.Bridge.right q175) 2) q1005 q1218 :);
                                           have q1220 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1202 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1208 q1211) q1219 :); have q1233 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                           (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right q788) q1035 (HeckeWeil.Money.Translate.unitP _ q1232 q1196) :); have q1234 := (q1001 q1233 q1198
                                           (HeckeWeil.Money.DB.mulLogP _ _ q1177) q1167 (HeckeWeil.Money.DB.mulLogP _ _ q1036) q1009 q1010 q1017 q1018 q1019 q1021 q1022 q1023 q1024 :); have q1235 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1225 q1228) q1231 q1234 :); have q1238 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1236 (HeckeWeil.Money.payLeft _ _ _ q1224 _ q1237) q1233 :);
                                           have q1239 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1199 q1220) (HeckeWeil.Money.stepTL _ _ _ q1235 q1238) :); have q1240 := (HeckeWeil.Money.stepLT _ _ _
                                           (HeckeWeil.Money.stepLL _ _ _ q1094 q1139) (HeckeWeil.Money.stepLT _ _ _ q1180 q1239) :); (HeckeWeil.Money.crash _ q1240 :) :); (HeckeWeil.Money.refuteLt _ _ q1241 :)
                                         have q1272 := fun (q1243 : q6 = q5 → q178 < q997 → q989 = q991 → q992 = q993 → q990 = q994 → 0 < q6 → q182 = q183 → q988 = q996 → 0 < R⁻¹ → Real.log R ≤ Real.log 1 → HeckeWeil.Money.scale 42853
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15 0) → Real.log (HeckeWeil.Money.NormLemma.qp 127 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 249999 0) → HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → q995 = -Real.log ε → q178 = q196 → q5 = q5 → q3 < q93 → q3 = q3 → q10 = q198 → q988 ≤ q986) (q1244 : q986 < q988) (q1245 : q989 = q991)
                                           (q1246 : q992 = q993) (q1247 : q990 = q994) (q1248 : q6 = q5) (q1249 : 0 < q6) (q1250 : q182 = q183) (q1251 : q988 = q996) (q1252 : 0 < R⁻¹) (q1253 : Real.log R ≤ Real.log 1)
                                           (q1254 : HeckeWeil.Money.scale 42853 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) (q1255 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1256 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1257 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) (q1258 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 127 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1259 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) (q1260 : HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q1261 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           (q1262 : Real.log 1 = 0) (q1263 : q995 = -Real.log ε) (q1264 : q178 = q196) (q1265 : q5 = q5) (q1266 : q3 < q93) (q1267 : q3 = q3) (q1268 : q10 = q198) => have q1271 := (fun
                                           (q1269 : q178 < q997) => have q1270 := (q1243 q1248 q1269 q1245 q1246 q1247 q1249 q1250 q1251 q1252 q1253 q1254 q1255 q1256 q1257 q1258 q1259 q1260 q1261 q1262 q1263 q1264 q1265 q1266 q1267 q1268 :);
                                           (HeckeWeil.Money.badPair _ _ q1244 q1270 :) :); (HeckeWeil.Money.refuteLt _ _ q1271 :)
                                         have q1301 := HeckeWeil.Money.payLeaf 295551702 147775851 (R⁻¹)
                                         let q1302 := HeckeWeil.Money.scale 147775851 q3
                                         have q1303 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 147775851 1) _ (HeckeWeil.Money.payLeft _ _ _ q1302 _ q1301)
                                         let q1304 := HeckeWeil.Money.scale 147775851 q4
                                         let q1305 := HeckeWeil.Money.scale 147775851 q5
                                         let q1306 := HeckeWeil.Money.scale 147775851 q6
                                         let q1307 := q1304 + (q1305 + q1306)
                                         let q1308 := HeckeWeil.Money.scale 551570000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q380
                                         let q1309 := HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q386
                                         let q1310 := q384 + q1309
                                         let q1311 := q1308 + q1310
                                         have q1312 := HeckeWeil.Money.payLeft _ _ _ q1311 _ (HeckeWeil.Money.payLeft _ _ _ q1307 _ q1303)
                                         let q1313 := HeckeWeil.Money.scale 30760000 q992
                                         let q1314 := HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q1313
                                         let q1315 := q387 + q1314
                                         let q1316 := HeckeWeil.Money.scale 30760000 q986
                                         let q1317 := HeckeWeil.Money.scale 30760000 q990
                                         let q1318 := q1317 + q388
                                         let q1319 := q1316 + q1318
                                         let q1320 := q1315 + q1319
                                         let q1321 := HeckeWeil.Money.scale 30760000 q989
                                         let q1322 := HeckeWeil.Money.scale 30760000 q995
                                         let q1323 := HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1322
                                         let q1324 := q1321 + q1323
                                         let q1325 := HeckeWeil.Money.scale 30760000 q988
                                         let q1326 := q1325 + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))
                                         let q1327 := q1326 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         let q1328 := q1324 + q1327
                                         let q1329 := q1320 + q1328
                                         have q1330 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1329 _ q1312)
                                         have q1331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 443327553 R⁻¹) _ (HeckeWeil.Money.payLeaf 147775851 147775851 q3)
                                         have q1332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 147775851 1) _ q1331
                                         have q1333 := HeckeWeil.Money.payLeft _ _ _ q1311 _ (HeckeWeil.Money.payLeft _ _ _ q1307 _ q1332)
                                         have q1335 := HeckeWeil.Money.payLeft _ _ _ q1306 _ (HeckeWeil.Money.payLeaf 0 147775851 q5)
                                         let q1336 := HeckeWeil.Money.scale 147775851 1 + (HeckeWeil.Money.scale 443327553 R⁻¹ + HeckeWeil.Money.scale 295551702 q3)
                                         have q1337 := HeckeWeil.Money.payRight _ _ _ q1336 _ (HeckeWeil.Money.payRight _ _ _ q1304 _ q1335)
                                         have q1338 := HeckeWeil.Money.payLeft _ _ _ q1329 _ (HeckeWeil.Money.payLeft _ _ _ q1311 _ q1337)
                                         let q1339 := q108 + q1306
                                         have q1340 := HeckeWeil.Money.payLeft _ _ _ q1339 _ (HeckeWeil.Money.payLeaf 0 147775851 q4)
                                         have q1341 := HeckeWeil.Money.payLeft _ _ _ q1311 _ (HeckeWeil.Money.payRight _ _ _ q1336 _ q1340)
                                         have q1342 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1329 _ q1341)
                                         let q1344 := q1336 + (q113 + q1339)
                                         have q1345 := HeckeWeil.Money.payRight _ _ _ q1344 _ (@HeckeWeil.Money.payRight 30760000 q1310 _ q1308 q182 (@HeckeWeil.Money.payLeft 30760000 q384 q414 q1309 q182
                                           (HeckeWeil.Money.payLeaf 30760000 30760000 q182)))
                                         have q1346 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1329 _ q1345)
                                         let q1347 := q414 + q1309
                                         let q1348 := q1344 + (q1308 + q1347)
                                         have q1349 := HeckeWeil.Money.payRight _ _ _ q1348 _ (@HeckeWeil.Money.payLeft 30760000 q1320 _ q1328 q178 (@HeckeWeil.Money.payLeft 30760000 q1315 _ q1319 q178
                                           (@HeckeWeil.Money.payLeft 30760000 q387 q422 q1314 q178 (HeckeWeil.Money.payLeaf 30760000 30760000 q178))))
                                         have q1352 := HeckeWeil.Money.payLeft _ _ _ q1327 _ (@HeckeWeil.Money.payRight 30760000 _ q1323 q1321 q995 (@HeckeWeil.Money.payRight 30760000 _ q1322 _ q995
                                           (@HeckeWeil.Money.payLeaf 0 30760000 q995)))
                                         let q1353 := q422 + q1314
                                         have q1354 := HeckeWeil.Money.payRight _ _ _ (q1353 + q1319) _ q1352
                                         have q1355 := HeckeWeil.Money.payRight _ _ _ q1353 _ (@HeckeWeil.Money.payRight 30760000 _ q1318 q1316 _ (@HeckeWeil.Money.payRight 30760000 _ q388 q1317 _ (@HeckeWeil.Money.payLeaf 0 30760000 _)))
                                         let q1356 := HeckeWeil.Money.scale 0 q995
                                         let q1357 := q1321 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1356) + q1327
                                         have q1358 := HeckeWeil.Money.payRight _ _ _ q1348 _ (HeckeWeil.Money.payLeft _ _ _ q1357 _ q1355)
                                         have q1360 := HeckeWeil.Money.payLeaf 30760000 123040000 (Real.log 1)
                                         have q1361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 551570000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q1360)
                                         have q1362 := HeckeWeil.Money.payRight _ _ _ q1344 _ (HeckeWeil.Money.payLeft _ _ _ q1347 _ q1361)
                                         let q1363 := q1316 + (q1317 + HeckeWeil.Money.scale 0 (Real.log ε))
                                         let q1364 := q1353 + q1363
                                         have q1365 := HeckeWeil.Money.payLeft _ _ _ (q1364 + q1357) _ q1362
                                         have q1367 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))
                                         have q1368 := HeckeWeil.Money.payRight _ _ _ q1321 _ (HeckeWeil.Money.payLeft _ _ _ q1356 _ q1367)
                                         have q1369 := HeckeWeil.Money.payRight _ _ _ q1364 _ (HeckeWeil.Money.payLeft _ _ _ q1327 _ q1368)
                                         have q1370 := HeckeWeil.Money.payRight _ _ _ (q1344 + (HeckeWeil.Money.scale 551570000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q440 + q1347)) _ q1369
                                         have q1371 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 551570000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q470)
                                         have q1372 := HeckeWeil.Money.payRight _ _ _ q1344 _ (HeckeWeil.Money.payLeft _ _ _ q1347 _ q1371)
                                         let q1373 := q1321 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1356)
                                         have q1374 := HeckeWeil.Money.payLeft _ _ _ (q1364 + (q1373 + q1327)) _ q1372
                                         have q1375 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))
                                         have q1376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1375
                                         have q1377 := HeckeWeil.Money.payRight _ _ _ q1373 _ (HeckeWeil.Money.payRight _ _ _ q1326 _ q1376)
                                         let q1378 := q1344 + (HeckeWeil.Money.scale 551570000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q477 + q1347)
                                         have q1379 := HeckeWeil.Money.payRight _ _ _ q1378 _ (HeckeWeil.Money.payRight _ _ _ q1364 _ q1377)
                                         have q1380 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1374 (HeckeWeil.Money.payNeg _ _ _ _ q1379)
                                         have q1383 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))
                                         have q1384 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ (HeckeWeil.Money.payRight _ _ _ q1325 _ q1383)
                                         have q1385 := HeckeWeil.Money.payRight _ _ _ q1364 _ (HeckeWeil.Money.payRight _ _ _ q1373 _ q1384)
                                         have q1386 := HeckeWeil.Money.payLeaf 551570000 215320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1387 := HeckeWeil.Money.payLeft _ _ _ q1347 _ (HeckeWeil.Money.payLeft _ _ _ q477 _ q1386)
                                         let q1388 := q1325 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))
                                         let q1389 := q1373 + (q1388 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q1390 := q1364 + q1389
                                         have q1391 := HeckeWeil.Money.payLeft _ _ _ q1390 _ (HeckeWeil.Money.payRight _ _ _ q1344 _ q1387)
                                         let q1392 := q1344 + (HeckeWeil.Money.scale 766890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q477 + q1347)
                                         have q1393 := HeckeWeil.Money.payScale 30760000 7 (q1378 + q1390) (q1392 + q1390) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1391
                                         have q1394 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 766890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q550)
                                         have q1395 := HeckeWeil.Money.payRight _ _ _ q1344 _ (HeckeWeil.Money.payLeft _ _ _ q1347 _ q1394)
                                         have q1396 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1393 (HeckeWeil.Money.payLeft _ _ _ q1390 _ q1395)
                                         have q1398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q452
                                         have q1399 := HeckeWeil.Money.payRight _ _ _ q1373 _ (HeckeWeil.Money.payRight _ _ _ q1388 _ q1398)
                                         let q1400 := q422 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q1313) + q1363
                                         let q1401 := q1344 + (HeckeWeil.Money.scale 766890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q556 + q1347)
                                         have q1402 := HeckeWeil.Money.payRight _ _ _ q1401 _ (HeckeWeil.Money.payRight _ _ _ q1400 _ q1399)
                                         have q1403 := HeckeWeil.Money.payScale 30760000 1 (q1401 + (q1400 + (q1373 + (q1388 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))))))) (q1401 + (q1400 + q1389)) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) q1402
                                         have q1404 := HeckeWeil.Money.payLeft _ _ _ q1363 _ (@HeckeWeil.Money.payRight 30760000 _ q1314 q422 _ (@HeckeWeil.Money.payLeft 30760000 _ _ q1313 _ (@HeckeWeil.Money.payLeaf 0 30760000 _)))
                                         have q1405 := HeckeWeil.Money.payRight _ _ _ q1401 _ (HeckeWeil.Money.payLeft _ _ _ q1389 _ q1404)
                                         have q1406 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1375
                                         have q1407 := HeckeWeil.Money.payRight _ _ _ q1373 _ (HeckeWeil.Money.payRight _ _ _ q1388 _ q1406)
                                         have q1408 := HeckeWeil.Money.payRight _ _ _ q1401 _ (HeckeWeil.Money.payRight _ _ _ q1400 _ q1407)
                                         have q1410 := HeckeWeil.Money.payLeaf 643850000 123040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1411 := HeckeWeil.Money.payLeft _ _ _ q1347 _ (HeckeWeil.Money.payLeft _ _ _ q477 _ q1410)
                                         let q1412 := q1373 + (q1388 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q1413 := q1400 + q1412
                                         have q1414 := HeckeWeil.Money.payLeft _ _ _ q1413 _ (HeckeWeil.Money.payRight _ _ _ q1344 _ q1411)
                                         let q1415 := HeckeWeil.Money.scale 643850000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q477
                                         have q1416 := HeckeWeil.Money.payScale 30760000 4 (q1344 + (q1415 + q1347) + q1413) (q1392 + q1413) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1414
                                         have q1417 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1416 (HeckeWeil.Money.payLeft _ _ _ q1413 _ q1395)
                                         have q1420 := HeckeWeil.Money.payRight _ _ _ q1344 _ (@HeckeWeil.Money.payRight 30760000 _ q1347 q1415 _ (@HeckeWeil.Money.payRight 30760000 _ q1309 q414 _
                                           (@HeckeWeil.Money.payLeft 30760000 _ _ q386 _ q510)))
                                         let q1421 := q1364 + q1412
                                         have q1422 := HeckeWeil.Money.payLeaf 643850000 61520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         let q1423 := q414 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q386)
                                         have q1424 := HeckeWeil.Money.payLeft _ _ _ q1423 _ (HeckeWeil.Money.payLeft _ _ _ q477 _ q1422)
                                         have q1425 := HeckeWeil.Money.payLeft _ _ _ q1421 _ (HeckeWeil.Money.payRight _ _ _ q1344 _ q1424)
                                         have q1426 := HeckeWeil.Money.payScale 30760000 2 (q1344 + (q1415 + q1423) + q1421) (q1344 + (HeckeWeil.Money.scale 705370000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q477 + q1423) + q1421)
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1425
                                         have q1427 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 705370000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q550)
                                         have q1428 := HeckeWeil.Money.payRight _ _ _ q1344 _ (HeckeWeil.Money.payLeft _ _ _ q1423 _ q1427)
                                         have q1429 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1426 (HeckeWeil.Money.payLeft _ _ _ q1421 _ q1428)
                                         have q1431 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))) _ (HeckeWeil.Money.payLeaf 0 30760000 q988)
                                         have q1432 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1431
                                         have q1433 := HeckeWeil.Money.payRight _ _ _ q1364 _ (HeckeWeil.Money.payRight _ _ _ q1373 _ q1432)
                                         let q1434 := HeckeWeil.Money.scale 705370000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q556
                                         let q1435 := q1344 + (q1434 + q1423)
                                         let q1436 := HeckeWeil.Money.scale 0 q988
                                         have q1437 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ (HeckeWeil.Money.payRight _ _ _ q1436 _ q1383)
                                         have q1438 := HeckeWeil.Money.payRight _ _ _ q1364 _ (HeckeWeil.Money.payRight _ _ _ q1373 _ q1437)
                                         have q1439 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ (HeckeWeil.Money.payLeaf 0 30760000 q995)
                                         let q1440 := q1436 + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))
                                         let q1441 := q1440 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         have q1442 := HeckeWeil.Money.payLeft _ _ _ q1441 _ (HeckeWeil.Money.payRight _ _ _ q1321 _ q1439)
                                         have q1443 := HeckeWeil.Money.payRight _ _ _ q1435 _ (HeckeWeil.Money.payRight _ _ _ q1364 _ q1442)
                                         have q1444 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1435 _ q1438) q1443
                                         let q1446 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1322
                                         let q1447 := q1321 + q1446 + q1441
                                         let q1448 := q1364 + q1447
                                         have q1449 := HeckeWeil.Money.payLeft _ _ _ q1448 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1344 q182 (@HeckeWeil.Money.payRight 30760000 _ q1423 q1434 q182
                                           (@HeckeWeil.Money.payLeft 30760000 q384 q414 _ q182 (HeckeWeil.Money.payLeaf 30760000 30760000 q182))))
                                         have q1450 := HeckeWeil.Money.payRight _ _ _ q1344 _ (@HeckeWeil.Money.payRight 30760000 _ q1310 q1434 _ (@HeckeWeil.Money.payRight 30760000 _ q1309 q384 _
                                           (@HeckeWeil.Money.payLeft 30760000 _ _ q386 _ q510)))
                                         have q1451 := HeckeWeil.Money.payRight _ _ _ q1344 _ (@HeckeWeil.Money.payRight 30760000 q1310 _ q1434 q7 (@HeckeWeil.Money.payRight 30760000 q1309 _ q384 q7
                                           (@HeckeWeil.Money.payRight 30760000 q386 q519 _ q7 (HeckeWeil.Money.payLeaf 30760000 30760000 q7))))
                                         have q1452 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1448 _ q1450) (HeckeWeil.Money.payLeft _ _ _ q1448 _ q1451)
                                         have q1456 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log ε)) _ (HeckeWeil.Money.payLeaf 0 30760000 q990)
                                         have q1457 := HeckeWeil.Money.payRight _ _ _ q1353 _ (HeckeWeil.Money.payRight _ _ _ q1316 _ q1456)
                                         let q1458 := q384 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q519)
                                         let q1459 := q1344 + (q1434 + q1458)
                                         have q1460 := HeckeWeil.Money.payRight _ _ _ q1459 _ (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1457)
                                         let q1461 := HeckeWeil.Money.scale 0 q990
                                         have q1462 := HeckeWeil.Money.payRight _ _ _ q1461 _ (HeckeWeil.Money.payLeaf 0 30760000 (Real.log ε))
                                         have q1463 := HeckeWeil.Money.payRight _ _ _ q1353 _ (HeckeWeil.Money.payRight _ _ _ q1316 _ q1462)
                                         have q1464 := HeckeWeil.Money.payRight _ _ _ q1459 _ (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1463)
                                         let q1465 := q1461 + q388
                                         have q1466 := HeckeWeil.Money.payLeft _ _ _ (q1316 + q1465) _ (@HeckeWeil.Money.payRight 30760000 q1314 _ q422 q992 (@HeckeWeil.Money.payRight 30760000 q1313 _ _ q992
                                           (@HeckeWeil.Money.payLeaf 30760000 30760000 q992)))
                                         have q1467 := HeckeWeil.Money.payRight _ _ _ q1459 _ (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1466)
                                         have q1469 := HeckeWeil.Money.payLeft _ _ _ q1447 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1353 q986 (@HeckeWeil.Money.payLeft 30760000 q1316 _ q1465 q986
                                           (@HeckeWeil.Money.payLeaf 30760000 30760000 q986)))
                                         have q1470 := HeckeWeil.Money.payRight _ _ _ q1344 _ (@HeckeWeil.Money.payLeft 30760000 q1434 _ q1458 _ (@HeckeWeil.Money.payRight 30760000 q556 _ _ _
                                           (@HeckeWeil.Money.payRight 30760000 q379 _ _ _ q483)))
                                         let q1471 := HeckeWeil.Money.scale 61520000 q986
                                         let q1472 := q1353 + (q1471 + q1465)
                                         have q1473 := HeckeWeil.Money.payLeft _ _ _ (q1472 + q1447) _ q1470
                                         have q1474 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1459 _ q1469) q1473
                                         have q1476 := HeckeWeil.Money.payLeft _ _ _ q1446 _ (HeckeWeil.Money.payLeaf 0 30760000 q989)
                                         have q1477 := HeckeWeil.Money.payRight _ _ _ q1472 _ (HeckeWeil.Money.payLeft _ _ _ q1441 _ q1476)
                                         let q1478 := HeckeWeil.Money.scale 92280000 (Real.log 1) + HeckeWeil.Money.scale 61520000 (Real.log R)
                                         let q1479 := HeckeWeil.Money.scale 705370000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1478 + q1458
                                         let q1480 := q1344 + q1479
                                         let q1481 := HeckeWeil.Money.scale 0 q989
                                         have q1482 := HeckeWeil.Money.payRight _ _ _ q1481 _ (HeckeWeil.Money.payLeft _ _ _ q1322 _ q1367)
                                         have q1483 := HeckeWeil.Money.payRight _ _ _ q1472 _ (HeckeWeil.Money.payLeft _ _ _ q1441 _ q1482)
                                         let q1484 := q1481 + q1323
                                         let q1485 := q1484 + q1441
                                         have q1486 := HeckeWeil.Money.payLeft _ _ _ q1485 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1353 q990 (@HeckeWeil.Money.payRight 30760000 q1465 q1318 q1471 q990
                                           (@HeckeWeil.Money.payLeft 30760000 q1461 q1317 q388 q990 (HeckeWeil.Money.payLeaf 0 30760000 q990))))
                                         have q1487 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1480 _ q1483) (HeckeWeil.Money.payRight _ _ _ q1480 _ q1486)
                                         have q1490 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payLeaf 0 147775851 q6)
                                         have q1491 := HeckeWeil.Money.payRight _ _ _ q1336 _ (HeckeWeil.Money.payRight _ _ _ q113 _ q1490)
                                         let q1492 := q1471 + q1318
                                         let q1493 := q1353 + q1492
                                         let q1494 := q1493 + q1485
                                         have q1495 := HeckeWeil.Money.payLeft _ _ _ q1494 _ (HeckeWeil.Money.payLeft _ _ _ q1479 _ q1491)
                                         have q1496 := HeckeWeil.Money.payLeft _ _ _ q1479 _ (@HeckeWeil.Money.payRight 147775851 _ _ q1336 q5 (@HeckeWeil.Money.payRight 147775851 _ _ q113 q5
                                           (@HeckeWeil.Money.payLeft 147775851 q108 q1305 q64 q5 (HeckeWeil.Money.payLeaf 0 147775851 q5))))
                                         let q1498 := q1305 + q64
                                         have q1499 := HeckeWeil.Money.payLeft _ _ _ q1498 _ (HeckeWeil.Money.payLeaf 0 147775851 q4)
                                         let q1500 := HeckeWeil.Money.scale 443327553 R⁻¹ + q1302
                                         let q1501 := HeckeWeil.Money.scale 147775851 1 + q1500
                                         have q1502 := HeckeWeil.Money.payLeft _ _ _ q1479 _ (HeckeWeil.Money.payRight _ _ _ q1501 _ q1499)
                                         have q1503 := HeckeWeil.Money.payLeft _ _ _ q1500 _ (HeckeWeil.Money.payLeaf 147775851 147775851 1)
                                         let q1504 := q1304 + q1498
                                         have q1505 := HeckeWeil.Money.payLeft 147775851 q1501 (HeckeWeil.Money.scale 295551702 1 + q1500) q1504 1 q1503
                                         have q1506 := HeckeWeil.Money.payLeft _ _ _ q1494 _ (HeckeWeil.Money.payLeft _ _ _ q1479 _ q1505)
                                         have q1507 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1494 _ q1502) q1506
                                         have q1509 := HeckeWeil.Money.payLeaf 705370000 213210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1510 := HeckeWeil.Money.payLeft _ _ _ q1458 _ (HeckeWeil.Money.payLeft _ _ _ q1478 _ q1509)
                                         let q1511 := q1501 + q1504
                                         have q1512 := HeckeWeil.Money.payLeft _ _ _ q1494 _ (HeckeWeil.Money.payRight _ _ _ q1511 _ q1510)
                                         let q1513 := q1511 + (HeckeWeil.Money.scale 918580000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1478 + q1458) + q1494
                                         have q1514 := HeckeWeil.Money.payScale 21321 10000 (q1511 + q1479 + q1494) q1513 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1512
                                         have q1517 := HeckeWeil.Money.payLeaf 490050000 428530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1518 := HeckeWeil.Money.payLeft _ _ _ q1458 _ (HeckeWeil.Money.payLeft _ _ _ q1478 _ q1517)
                                         have q1519 := HeckeWeil.Money.payLeft _ _ _ q1494 _ (HeckeWeil.Money.payRight _ _ _ q1511 _ q1518)
                                         let q1520 := q1511 + (HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1478 + q1458)
                                         let q1521 := q1520 + q1494
                                         have q1522 := HeckeWeil.Money.payScale 10000 42853 q1521 q1513 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1519
                                         have q1523 := HeckeWeil.Money.payRight _ _ _ q1493 _ (@HeckeWeil.Money.payRight 30760000 q1441 _ q1484 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1440 _
                                           (@HeckeWeil.Money.payRight 30760000 _ _ _ _ q452)))
                                         let q1524 := q1440 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
                                         let q1525 := q1484 + q1524
                                         let q1526 := q1493 + q1525
                                         have q1527 := HeckeWeil.Money.payScale 10000 3076 q1521 (q1520 + q1526) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (HeckeWeil.Money.payRight _ _ _ q1520 _ q1523)
                                         have q1529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 92280000 (Real.log 1)) _ q483
                                         have q1530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1529
                                         have q1531 := HeckeWeil.Money.payRight _ _ _ q1511 _ (HeckeWeil.Money.payLeft _ _ _ q1458 _ q1530)
                                         have q1532 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q565)
                                         have q1533 := HeckeWeil.Money.payRight _ _ _ q1511 _ (HeckeWeil.Money.payLeft _ _ _ q1458 _ q1532)
                                         have q1535 := HeckeWeil.Money.payLeaf 443327553 147775851 (R⁻¹)
                                         have q1536 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 147775851 1) _ (HeckeWeil.Money.payLeft _ _ _ q1302 _ q1535)
                                         let q1537 := HeckeWeil.Money.scale 490050000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q572 + q1458
                                         have q1538 := HeckeWeil.Money.payLeft _ _ _ q1537 _ (HeckeWeil.Money.payLeft _ _ _ q1504 _ q1536)
                                         let q1541 := HeckeWeil.Money.scale 147775851 1 + (HeckeWeil.Money.scale 591103404 R⁻¹ + q1302) + q1504
                                         let q1542 := q1541 + q1537
                                         have q1543 := HeckeWeil.Money.payRight _ _ _ q1542 _ (@HeckeWeil.Money.payLeft 30760000 _ q1493 q1525 q178 (@HeckeWeil.Money.payLeft 30760000 q1315 q1353 q1492 q178
                                           (@HeckeWeil.Money.payLeft 30760000 q387 q422 q1314 q178 (HeckeWeil.Money.payLeaf 30760000 30760000 q178))))
                                         have q1544 := HeckeWeil.Money.payLeaf 490050000 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1545 := HeckeWeil.Money.payLeft _ _ _ q1458 _ (HeckeWeil.Money.payLeft _ _ _ q572 _ q1544)
                                         let q1546 := q1315 + q1492
                                         let q1547 := q1546 + q1525
                                         have q1548 := HeckeWeil.Money.payLeft _ _ _ q1547 _ (HeckeWeil.Money.payRight _ _ _ q1541 _ q1545)
                                         let q1549 := HeckeWeil.Money.scale 520810000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q572
                                         let q1550 := q1549 + q1458
                                         let q1551 := q1541 + q1550
                                         have q1552 := HeckeWeil.Money.payScale 30760000 1 (q1542 + q1547) (q1551 + q1547) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1548
                                         have q1553 := HeckeWeil.Money.payRight _ _ _ q1551 _ (@HeckeWeil.Money.payRight 30760000 q1525 _ q1546 q989 (@HeckeWeil.Money.payLeft 30760000 q1484 q1324 q1524 q989
                                           (@HeckeWeil.Money.payLeft 30760000 q1481 q1321 q1323 q989 (HeckeWeil.Money.payLeaf 0 30760000 q989))))
                                         have q1555 := HeckeWeil.Money.payLeft _ _ _ q1318 _ (HeckeWeil.Money.payLeaf 30760000 30760000 q986)
                                         have q1556 := HeckeWeil.Money.payLeft _ _ _ (q1324 + q1524) _ (HeckeWeil.Money.payRight _ _ _ q1315 _ q1555)
                                         have q1557 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))) _ (HeckeWeil.Money.payLeaf 0 30760000 q988)
                                         have q1558 := HeckeWeil.Money.payLeft 30760000 q1440 q1326 (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) q988 q1557
                                         have q1559 := HeckeWeil.Money.payRight _ _ _ q1320 _ (HeckeWeil.Money.payRight _ _ _ q1324 _ q1558)
                                         have q1561 := HeckeWeil.Money.payLeaf 295551702 295551702 (R⁻¹)
                                         have q1562 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 147775851 1) _ (HeckeWeil.Money.payLeft _ _ _ q1302 _ q1561)
                                         have q1563 := HeckeWeil.Money.payLeft _ _ _ q1550 _ (HeckeWeil.Money.payLeft _ _ _ q1504 _ q1562)
                                         let q1564 := HeckeWeil.Money.scale 147775851 1 + (HeckeWeil.Money.scale 295551702 R⁻¹ + q1302)
                                         have q1565 := HeckeWeil.Money.payScale 147775851 2 (q1564 + q1504 + q1550 + q1329) (q1551 + q1329) (R⁻¹) (HeckeWeil.Money.payLeft _ _ _ q1329 _ q1563)
                                         have q1566 := HeckeWeil.Money.payRight _ _ _ q1305 _ (HeckeWeil.Money.payLeaf 0 147775851 q6)
                                         have q1567 := HeckeWeil.Money.payRight 147775851 q1498 (q1305 + q1306) q1304 q6 q1566
                                         have q1568 := HeckeWeil.Money.payLeft _ _ _ q1550 _ (HeckeWeil.Money.payRight _ _ _ q1564 _ q1567)
                                         have q1571 := HeckeWeil.Money.payRight _ _ _ q1549 _ (@HeckeWeil.Money.payRight 30760000 q1309 _ q384 q7 (@HeckeWeil.Money.payRight 30760000 q386 q519 _ q7
                                           (HeckeWeil.Money.payLeaf 30760000 30760000 q7)))
                                         let q1572 := q1564 + q1307
                                         have q1573 := HeckeWeil.Money.payLeft _ _ _ q1329 _ (HeckeWeil.Money.payRight _ _ _ q1572 _ q1571)
                                         have q1574 := HeckeWeil.Money.payRight _ _ _ q1572 _ (@HeckeWeil.Money.payLeft 30760000 q1549 _ q1310 _ (@HeckeWeil.Money.payLeft 30760000 _ _ q572 _ (@HeckeWeil.Money.payLeaf 520810000 30760000 _)))
                                         have q1575 := HeckeWeil.Money.payScale 30760000 1 (q1572 + (q1549 + q1310) + q1329) (q1572 + (HeckeWeil.Money.scale 551570000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q572 + q1310) + q1329)
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1329 _ q1574)
                                         have q1576 := HeckeWeil.Money.payLeft _ _ _ q1329 _ (@HeckeWeil.Money.payRight 30760000 _ q1311 q1572 _ (@HeckeWeil.Money.payLeft 30760000 _ q1308 q1310 _
                                           (@HeckeWeil.Money.payRight 30760000 q572 q380 _ _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q596))))
                                         have q1584 := fun (q1273 : q986 < q988 → q178 < q997 → q989 = q991 → q992 = q993 → q990 = q994 → q182 = q183 → q988 = q996 → HeckeWeil.Money.scale 42853 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15 0) → Real.log
                                           (HeckeWeil.Money.NormLemma.qp 127 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0) → HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → q995 = -Real.log ε → q178 = q196 → q10 = q198 → q167 < q7)
                                           (q1274 : q3 = q3 → q5 = q5 → q6 = q5 → q3 < q93 → q91 < q6 → q6 ≤ HeckeWeil.Money.scale 2 1) (q1275 : q6 = q5) (q1276 : q178 < q997) (q1277 : q989 = q991) (q1278 : q992 = q993)
                                           (q1279 : q990 = q994) (q1280 : 0 < q6) (q1281 : q182 = q183) (q1282 : q988 = q996) (q1283 : 0 < R⁻¹) (q1284 : Real.log R ≤ Real.log 1) (q1285 : HeckeWeil.Money.scale 42853 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) (q1286 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1287 : Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1288 : Real.log (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15 0)) (q1289 : Real.log (HeckeWeil.Money.NormLemma.qp 127 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1290 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) (q1291 : HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q1292 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           (q1293 : Real.log 1 = 0) (q1294 : q995 = -Real.log ε) (q1295 : q178 = q196) (q1296 : q5 = q5) (q1297 : q3 < q93) (q1298 : q3 = q3) (q1299 : q10 = q198) =>
                                           have q1334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1330 (HeckeWeil.Money.payLeft _ _ _ q1329 _ q1333) (HeckeWeil.Money.flipEq _ _ q1298) :);
                                           have q1343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1338 q1342 (HeckeWeil.Money.weakenEq _ _ q1296) :); have q1350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1346 q1349
                                           (HeckeWeil.Money.flipEq _ _ q1295) :); have q1351 := (HeckeWeil.Money.stepLL _ _ _ q1334 (HeckeWeil.Money.stepLL _ _ _ q1343 q1350) :); have q1359 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ q1348 _ q1354) (HeckeWeil.Money.payNeg _ _ _ _ q1358) (HeckeWeil.Money.weakenEq _ _ q1294) :); have q1366 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1365
                                           (@HeckeWeil.Money.payZero 123040000 _) (HeckeWeil.Money.weakenEq _ _ q1293) :); have q1381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1370 q1380 (@HeckeWeil.Money.weakenEq _ _ q1290) :);
                                           have q1382 := (HeckeWeil.Money.stepLL _ _ _ q1359 (HeckeWeil.Money.stepLL _ _ _ q1366 q1381) :); have q1397 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ q1378 _ q1385) q1396 (@HeckeWeil.Money.weakenEq _ _ q1289) :); have q1409 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1403 q1405) q1408 (@HeckeWeil.Money.flipEq _ _ q1288) :); have q1418 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1417
                                           (@HeckeWeil.Money.payRight 30760000 q1413 _ _ _ (@HeckeWeil.Money.payLeft 30760000 q1400 q1364 q1412 _ q1404)) (@HeckeWeil.Money.flipEq _ _ q1287) :);
                                           have q1419 := (HeckeWeil.Money.stepLL _ _ _ q1397 (HeckeWeil.Money.stepLL _ _ _ q1409 q1418) :); have q1430 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1421 _ q1420) q1429
                                           (@HeckeWeil.Money.weakenEq _ _ q1286) :); have q1445 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1435 _ q1433) q1444 (HeckeWeil.Money.weakenEq _ _ q1282) :);
                                           have q1453 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1449 q1452 (HeckeWeil.Money.weakenEq _ _ q1281) :); have q1454 := (HeckeWeil.Money.stepLL _ _ _ q1430
                                           (HeckeWeil.Money.stepLL _ _ _ q1445 q1453) :); have q1455 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1351 q1382) (HeckeWeil.Money.stepLL _ _ _ q1419 q1454) :);
                                           have q1468 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1460 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1464 q1467) (HeckeWeil.Money.weakenEq _ _ q1279) :);
                                           have q1475 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1467 q1474 (HeckeWeil.Money.weakenEq _ _ q1278) :); have q1488 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ q1480 _ q1477) q1487 (HeckeWeil.Money.weakenEq _ _ q1277) :); have q1489 := (HeckeWeil.Money.stepLL _ _ _ q1468 (HeckeWeil.Money.stepLL _ _ _ q1475 q1488) :);
                                           have q1497 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1495 (HeckeWeil.Money.payLeft _ _ _ q1494 _ q1496) (HeckeWeil.Money.weakenEq _ _ q1275) :); have q1508 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@HeckeWeil.Money.payLeft 147775851 _ _ q1494 q3 (@HeckeWeil.Money.payLeft 147775851 _ _ q1479 q3 (@HeckeWeil.Money.payLeft 147775851 _ q1336 _ q3 q1332))) q1507 q1297 :);
                                           have q1515 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 21321 6931 _ _ _ q1506) q1514 q1292 :); have q1516 := (HeckeWeil.Money.stepLT _ _ _ q1497
                                           (HeckeWeil.Money.stepTT _ _ _ q1508 q1515) :); have q1528 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1522 q1527 q1285 :); have q1534 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payLeft _ _ _ q1526 _ q1531) (HeckeWeil.Money.payLeft _ _ _ q1526 _ q1533) q1284 :); have q1539 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 147775851 _)
                                           (HeckeWeil.Money.payLeft _ _ _ q1526 _ q1538) q1283 :); have q1540 := (HeckeWeil.Money.stepLT _ _ _ q1528 (HeckeWeil.Money.stepLT _ _ _ q1534 q1539) :);
                                           have q1554 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1543 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1552 q1553) q1276 :); have q1583 := (fun (q1300 : q986 < q988) =>
                                           have q1560 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1551 _ q1556) (HeckeWeil.Money.payRight _ _ _ q1551 _ q1559) q1300 :);
                                           have q1569 := (q1273 q1300 q1276 q1277 q1278 q1279 q1281 q1282 q1285 q1286 q1287 q1288 q1289 q1290 q1291 q1292 q1293 q1294 q1295 q1299 :); have q1570 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1565
                                           (HeckeWeil.Money.payLeft _ _ _ q1329 _ q1568) (HeckeWeil.Money.protectCut _ q172 q1569 q1280) :); have q1577 := (q1274 q1298 q1296 q1275 q1297 (HeckeWeil.Money.protectCut _ q172 q1569 q1280) :);
                                           have q1578 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q6) _ (HeckeWeil.Money.scale 2 1) _ q30 q1280 q1577 :); have q1579 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1573
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1575 q1576) q1578 :); have q1580 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q1554 q1560) (HeckeWeil.Money.stepTL _ _ _ q1570 q1579) :);
                                           have q1581 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1489 q1516) (HeckeWeil.Money.stepTT _ _ _ q1540 q1580) :); (HeckeWeil.Money.crash _
                                           (HeckeWeil.Money.stepLT _ _ _ q1455 q1581) :) :); (HeckeWeil.Money.refuteLt _ _ q1583 :)
                                         have q1605 := HeckeWeil.Money.payLeft _ _ _ q379 _ (HeckeWeil.Money.payLeaf 0 30760000 q10)
                                         have q1606 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 92280000 (Real.log 1)) _ q1605
                                         have q1607 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478310080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1606
                                         let q1608 := q387 + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
                                         let q1609 := q386 + q1608
                                         let q1610 := q385 + q1609
                                         let q1611 := q1313 + q1316
                                         let q1612 := q388 + q1321
                                         let q1613 := q1611 + (q1317 + q1612)
                                         let q1614 := q1613 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + (q1322 + q1325) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0)))))
                                         have q1615 := HeckeWeil.Money.payLeft _ _ _ q1614 _ (HeckeWeil.Money.payLeft _ _ _ q1610 _ q1607)
                                         have q1616 := HeckeWeil.Money.payRight _ _ _ q211 _ (HeckeWeil.Money.payLeaf 0 30760000 (Real.log R))
                                         have q1617 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 92280000 (Real.log 1)) _ q1616
                                         have q1618 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478310080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1617
                                         have q1619 := HeckeWeil.Money.payLeft _ _ _ q1614 _ (HeckeWeil.Money.payLeft _ _ _ q1610 _ q1618)
                                         let q1621 := HeckeWeil.Money.scale 92280000 (Real.log 1) + q630
                                         let q1622 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478310080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1621
                                         have q1623 := HeckeWeil.Money.payRight 30760000 q1610 (q415 + q1609) q1622 q182 (HeckeWeil.Money.payLeft _ _ _ q1609 _ q409)
                                         have q1624 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1614 _ q1623)
                                         have q1625 := HeckeWeil.Money.payRight _ _ _ q1622 _ (@HeckeWeil.Money.payRight 30760000 q1609 _ q415 q178 (@HeckeWeil.Money.payRight 30760000 q1608 _ q386 q178
                                           (@HeckeWeil.Money.payLeft 30760000 q387 q422 _ q178 (HeckeWeil.Money.payLeaf 30760000 30760000 q178))))
                                         have q1627 := HeckeWeil.Money.payLeft _ _ _ q1325 _ (HeckeWeil.Money.payLeaf 0 30760000 q995)
                                         have q1628 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ q1627
                                         have q1629 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q1628
                                         let q1630 := q422 + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
                                         let q1631 := q386 + q1630
                                         let q1632 := q415 + q1631
                                         let q1633 := q1622 + q1632
                                         have q1634 := HeckeWeil.Money.payRight _ _ _ q1633 _ (HeckeWeil.Money.payRight _ _ _ q1613 _ q1629)
                                         let q1635 := q1356 + q1325
                                         let q1636 := HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1635 + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q1637 := HeckeWeil.Money.payLeft _ _ _ q1636 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1611 _ (@HeckeWeil.Money.payRight 30760000 _ q1612 q1317 _
                                           (@HeckeWeil.Money.payLeft 30760000 _ q388 q1321 _ (HeckeWeil.Money.payLeaf 0 30760000 (Real.log ε)))))
                                         have q1638 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1633 _ q1637)
                                         have q1640 := HeckeWeil.Money.payLeaf 30760000 61520000 (Real.log 1)
                                         have q1641 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478310080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                           (HeckeWeil.Money.payLeft _ _ _ q630 _ q1640)
                                         let q1642 := q1611 + (q1317 + (HeckeWeil.Money.scale 0 (Real.log ε) + q1321))
                                         have q1643 := HeckeWeil.Money.payLeft _ _ _ (q1642 + q1636) _ (HeckeWeil.Money.payLeft _ _ _ q1632 _ q1641)
                                         have q1645 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478310080000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 30760000 (Real.log 1) + q630) + q1632) _ (@HeckeWeil.Money.payRight 30760000 _ q1636 q1642 _ (@HeckeWeil.Money.payLeft 30760000 _ _ _ _
                                           (@HeckeWeil.Money.payLeft 30760000 _ _ q1635 _ q1367)))
                                         have q1646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478310080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                           (HeckeWeil.Money.payLeft _ _ _ q630 _ q470)
                                         let q1647 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1635
                                         have q1648 := HeckeWeil.Money.payLeft _ _ _ (q1642 + (q1647 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q1632 _ q1646)
                                         have q1649 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))) _ q1376
                                         have q1650 := HeckeWeil.Money.payRight _ _ _ q1642 _ (HeckeWeil.Money.payRight _ _ _ q1647 _ q1649)
                                         let q1651 := HeckeWeil.Money.scale 61520000 (Real.log 1) + q630
                                         let q1652 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478310080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1651 + q1632
                                         have q1653 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1652 _ q1650)
                                         have q1657 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1383
                                         have q1658 := HeckeWeil.Money.payRight _ _ _ q1642 _ (HeckeWeil.Money.payRight _ _ _ q1647 _ q1657)
                                         have q1659 := HeckeWeil.Money.payLeaf 1478310080000 215320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1660 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1) _ q1659
                                         have q1661 := HeckeWeil.Money.payLeft _ _ _ q1632 _ (HeckeWeil.Money.payLeft _ _ _ q1651 _ q1660)
                                         let q1662 := q1642 + (q1647 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))
                                         let q1663 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478525400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1651
                                         have q1664 := HeckeWeil.Money.payScale 30760000 7 (q1652 + q1662) (q1663 + q1632 + q1662) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1662 _ q1661)
                                         have q1665 := HeckeWeil.Money.payLeft _ _ _ q1662 _ (@HeckeWeil.Money.payLeft 30760000 q1663 _ q1632 _ (@HeckeWeil.Money.payRight 30760000 q1651 q1621 _ _
                                           (@HeckeWeil.Money.payLeft 30760000 _ _ q630 _ q550)))
                                         have q1667 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))) _ q1398
                                         have q1668 := HeckeWeil.Money.payRight _ _ _ q1642 _ (HeckeWeil.Money.payRight _ _ _ q1647 _ q1667)
                                         let q1669 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478525400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1621
                                         let q1670 := q415 + (q386 + (q422 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
                                         let q1671 := q1669 + q1670
                                         have q1672 := HeckeWeil.Money.payScale 30760000 1 (q1671 + (q1642 + (q1647 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))))) (q1671 + q1662) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
                                           (HeckeWeil.Money.payRight _ _ _ q1671 _ q1668)
                                         have q1673 := HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payRight 30760000 _ q1630 q386 _ (@HeckeWeil.Money.payRight 30760000 _ _ q422 _ (@HeckeWeil.Money.payLeaf 0 30760000 _)))
                                         have q1674 := HeckeWeil.Money.payLeft _ _ _ q1662 _ (HeckeWeil.Money.payRight _ _ _ q1669 _ q1673)
                                         have q1675 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))) _ q1406
                                         have q1676 := HeckeWeil.Money.payRight _ _ _ q1642 _ (HeckeWeil.Money.payRight _ _ _ q1647 _ q1675)
                                         have q1678 := HeckeWeil.Money.payLeaf 1478402360000 123040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1679 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1) _ q1678
                                         have q1680 := HeckeWeil.Money.payLeft _ _ _ q1670 _ (HeckeWeil.Money.payLeft _ _ _ q1651 _ q1679)
                                         let q1681 := q1642 + (q1647 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))
                                         let q1682 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478402360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1651
                                         have q1683 := HeckeWeil.Money.payScale 30760000 4 (q1682 + q1670 + q1681) (q1663 + q1670 + q1681) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1681 _ q1680)
                                         have q1684 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478525400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                           (HeckeWeil.Money.payLeft _ _ _ q630 _ q550)
                                         have q1685 := HeckeWeil.Money.payLeft _ _ _ q1681 _ (HeckeWeil.Money.payLeft _ _ _ q1670 _ q1684)
                                         have q1687 := HeckeWeil.Money.payLeaf 1478402360000 61520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1688 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1) _ q1687
                                         let q1689 := q465 + q1631
                                         have q1690 := HeckeWeil.Money.payLeft _ _ _ q1689 _ (HeckeWeil.Money.payLeft _ _ _ q1651 _ q1688)
                                         have q1691 := HeckeWeil.Money.payScale 30760000 2 (q1682 + q1689 + q1681) (HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478463880000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q1651 + q1689 + q1681) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1681 _ q1690)
                                         have q1692 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1691 (@HeckeWeil.Money.payLeft 30760000 _ _ q1681 _ (@HeckeWeil.Money.payLeft 30760000 _ _ q1689 _
                                           (@HeckeWeil.Money.payRight 30760000 q1651 q1621 _ _ (HeckeWeil.Money.payLeft _ _ _ q630 _ q550))))
                                         have q1694 := HeckeWeil.Money.payRight _ _ _ q1356 _ (HeckeWeil.Money.payLeaf 0 30760000 q988)
                                         have q1695 := HeckeWeil.Money.payRight 30760000 (q1356 + q1436) q1635 (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) q988 q1694
                                         have q1696 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q1695
                                         let q1697 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478463880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1621
                                         let q1698 := q1697 + q1689
                                         have q1699 := HeckeWeil.Money.payRight _ _ _ q1698 _ (HeckeWeil.Money.payRight _ _ _ q1642 _ q1696)
                                         have q1700 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1383
                                         have q1701 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + (q1356 + q1436)) _ q1700
                                         have q1702 := HeckeWeil.Money.payRight _ _ _ q1698 _ (HeckeWeil.Money.payRight _ _ _ q1642 _ q1701)
                                         have q1703 := HeckeWeil.Money.payLeft _ _ _ q1436 _ (HeckeWeil.Money.payLeaf 0 30760000 q995)
                                         let q1704 := q1322 + q1436
                                         have q1705 := HeckeWeil.Money.payRight 30760000 (q1356 + q1436) q1704 (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) q995 q1703
                                         have q1706 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q1705
                                         have q1707 := HeckeWeil.Money.payRight _ _ _ q1698 _ (HeckeWeil.Money.payRight _ _ _ q1642 _ q1706)
                                         let q1711 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1704 + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q1712 := q1642 + q1711
                                         have q1713 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1697 q7 (@HeckeWeil.Money.payRight 30760000 q1631 _ q385 q7
                                           (@HeckeWeil.Money.payLeft 30760000 q386 q519 q1630 q7 (HeckeWeil.Money.payLeaf 30760000 30760000 q7))))
                                         have q1714 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 30760000 _ _ _ _ (@HeckeWeil.Money.payRight 30760000 _ _ q1697 _ (@HeckeWeil.Money.payLeft 30760000 _ q385 q1631 _
                                           (HeckeWeil.Money.payRight _ _ _ q384 _ q510)))) q1713
                                         let q1716 := q385 + (q519 + q1630)
                                         let q1717 := q1697 + q1716
                                         have q1718 := HeckeWeil.Money.payRight _ _ _ q1717 _ (@HeckeWeil.Money.payLeft 30760000 _ q1642 q1711 q990 (@HeckeWeil.Money.payRight 30760000 _ _ q1611 q990
                                           (@HeckeWeil.Money.payLeft 30760000 q1461 q1317 _ q990 (HeckeWeil.Money.payLeaf 0 30760000 q990))))
                                         have q1719 := HeckeWeil.Money.payLeft _ _ _ q1711 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1611 _ (@HeckeWeil.Money.payRight 30760000 _ q1612 q1461 _
                                           (@HeckeWeil.Money.payLeft 30760000 _ q388 q1321 _ (HeckeWeil.Money.payLeaf 0 30760000 (Real.log ε)))))
                                         let q1720 := q1461 + q1612
                                         have q1721 := HeckeWeil.Money.payLeft _ _ _ q1720 _ (@HeckeWeil.Money.payLeft 30760000 q1313 _ q1316 q992 (@HeckeWeil.Money.payLeaf 30760000 30760000 q992))
                                         have q1722 := HeckeWeil.Money.payRight _ _ _ q1717 _ (HeckeWeil.Money.payLeft _ _ _ q1711 _ q1721)
                                         have q1723 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1717 _ q1719) q1722
                                         have q1725 := HeckeWeil.Money.payRight _ _ _ q1313 _ (HeckeWeil.Money.payLeaf 30760000 30760000 q986)
                                         have q1726 := HeckeWeil.Money.payLeft _ _ _ q1711 _ (HeckeWeil.Money.payLeft _ _ _ q1720 _ q1725)
                                         have q1727 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1717 _ q1726) (@HeckeWeil.Money.payLeft 30760000 q1717 _ _ _ (@HeckeWeil.Money.payLeft 30760000 q1697 _ q1716 _
                                           (@HeckeWeil.Money.payRight 30760000 q1621 _ _ _ q1617)))
                                         let q1729 := q1313 + q1471
                                         have q1730 := HeckeWeil.Money.payRight _ _ _ q1729 _ (@HeckeWeil.Money.payRight 30760000 _ q1612 q1461 q989 (@HeckeWeil.Money.payRight 30760000 q1481 q1321 q388 q989
                                           (HeckeWeil.Money.payLeaf 0 30760000 q989)))
                                         let q1731 := HeckeWeil.Money.scale 92280000 (Real.log 1) + q683
                                         let q1732 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478463880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1731 + q1716
                                         have q1733 := HeckeWeil.Money.payRight _ _ _ q1732 _ (HeckeWeil.Money.payLeft _ _ _ q1711 _ q1730)
                                         have q1734 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q1704 _ q1367)
                                         let q1735 := q388 + q1481
                                         have q1736 := HeckeWeil.Money.payRight _ _ _ (q1729 + (q1461 + q1735)) _ q1734
                                         let q1737 := HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1704
                                         let q1738 := q1737 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q1739 := HeckeWeil.Money.payLeft _ _ _ q1738 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1729 q990 (@HeckeWeil.Money.payLeft 30760000 q1461 q1317 q1735 q990
                                           (HeckeWeil.Money.payLeaf 0 30760000 q990)))
                                         have q1740 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1732 _ q1736) (HeckeWeil.Money.payRight _ _ _ q1732 _ q1739)
                                         have q1742 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1478463880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1024382199132 1)
                                         have q1743 := HeckeWeil.Money.payLeft _ _ _ q1716 _ (HeckeWeil.Money.payLeft _ _ _ q1731 _ q1742)
                                         let q1744 := q1729 + (q1317 + q1735)
                                         let q1745 := q1744 + q1738
                                         let q1746 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1478463880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1731 + q1716 + q1745
                                         have q1747 := HeckeWeil.Money.payScale 147797172 6931 q1746 (q1732 + q1745) 1 (HeckeWeil.Money.payLeft _ _ _ q1745 _ q1743)
                                         have q1748 := HeckeWeil.Money.payLeaf 1478463880000 1477971720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1749 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1748
                                         have q1750 := HeckeWeil.Money.payLeft _ _ _ q1716 _ (HeckeWeil.Money.payLeft _ _ _ q1731 _ q1749)
                                         let q1751 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2956435600000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1731 + q1716 + q1745
                                         have q1752 := HeckeWeil.Money.payScale 147797172 10000 q1746 q1751 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1745 _ q1750)
                                         have q1756 := HeckeWeil.Money.payLeaf 1478677090000 1477758510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1757 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1756
                                         have q1758 := HeckeWeil.Money.payLeft _ _ _ q1716 _ (HeckeWeil.Money.payLeft _ _ _ q1731 _ q1757)
                                         let q1759 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1478677090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1731 + q1716 + q1745
                                         have q1760 := HeckeWeil.Money.payScale 147775851 10000 q1759 q1751 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1745 _ q1758)
                                         have q1761 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1478677090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1024382199132 1)
                                         have q1762 := HeckeWeil.Money.payLeft _ _ _ q1716 _ (HeckeWeil.Money.payLeft _ _ _ q1731 _ q1761)
                                         let q1763 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478677090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1731 + q1716 + q1745
                                         have q1764 := HeckeWeil.Money.payScale 147775851 6932 q1759 q1763 1 (HeckeWeil.Money.payLeft _ _ _ q1745 _ q1762)
                                         have q1766 := HeckeWeil.Money.payLeaf 1478248560000 428530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1767 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1) _ q1766
                                         have q1768 := HeckeWeil.Money.payLeft _ _ _ q1716 _ (HeckeWeil.Money.payLeft _ _ _ q1731 _ q1767)
                                         let q1769 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478248560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1731
                                         let q1770 := q1769 + q1716
                                         let q1771 := q1770 + q1745
                                         have q1772 := HeckeWeil.Money.payScale 10000 42853 q1771 q1763 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1745 _ q1768)
                                         have q1773 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q452
                                         have q1774 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))) _ q1773
                                         have q1775 := HeckeWeil.Money.payRight _ _ _ q1744 _ (HeckeWeil.Money.payRight _ _ _ q1737 _ q1774)
                                         let q1776 := q1737 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q1777 := q1744 + q1776
                                         have q1778 := HeckeWeil.Money.payScale 10000 3076 q1771 (q1770 + q1777) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (HeckeWeil.Money.payRight _ _ _ q1770 _ q1775)
                                         have q1780 := HeckeWeil.Money.payRight _ _ _ q1769 _ (@HeckeWeil.Money.payRight 30760000 _ _ q385 q178 (@HeckeWeil.Money.payRight 30760000 q1608 q1630 q519 q178
                                           (@HeckeWeil.Money.payLeft 30760000 q387 q422 _ q178 (HeckeWeil.Money.payLeaf 30760000 30760000 q178))))
                                         have q1781 := HeckeWeil.Money.payLeaf 1478248560000 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1782 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1) _ q1781
                                         let q1783 := q385 + (q519 + q1608)
                                         have q1784 := HeckeWeil.Money.payLeft _ _ _ q1783 _ (HeckeWeil.Money.payLeft _ _ _ q1731 _ q1782)
                                         let q1785 := HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478279320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1731
                                         let q1786 := q1785 + q1783
                                         have q1787 := HeckeWeil.Money.payScale 30760000 1 (q1769 + q1783 + q1777) (q1786 + q1777) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1777 _ q1784)
                                         have q1788 := HeckeWeil.Money.payLeft _ _ _ q1776 _ (@HeckeWeil.Money.payRight 30760000 _ _ q1729 q989 (@HeckeWeil.Money.payRight 30760000 q1735 q1612 q1317 q989
                                           (@HeckeWeil.Money.payRight 30760000 q1481 q1321 q388 q989 (HeckeWeil.Money.payLeaf 0 30760000 q989))))
                                         have q1789 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1787 (HeckeWeil.Money.payRight _ _ _ q1786 _ q1788)
                                         have q1791 := HeckeWeil.Money.payRight _ _ _ q1322 _ (HeckeWeil.Money.payLeaf 0 30760000 q988)
                                         have q1792 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ q1791
                                         have q1793 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + (HeckeWeil.Money.scale 30760000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q1792
                                         have q1794 := HeckeWeil.Money.payRight _ _ _ q1786 _ (HeckeWeil.Money.payRight _ _ _ q1613 _ q1793)
                                         have q1796 := HeckeWeil.Money.payRight _ _ _ q1785 _ (@HeckeWeil.Money.payRight 30760000 q1609 _ q385 q7 (@HeckeWeil.Money.payLeft 30760000 q386 q519 q1608 q7
                                           (HeckeWeil.Money.payLeaf 30760000 30760000 q7)))
                                         have q1797 := HeckeWeil.Money.payLeaf 1478279320000 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1798 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024382199132 1) _ q1797
                                         have q1799 := HeckeWeil.Money.payLeft _ _ _ q1610 _ (HeckeWeil.Money.payLeft _ _ _ q1731 _ q1798)
                                         have q1800 := HeckeWeil.Money.payScale 30760000 1 (q1785 + q1610 + q1614) (HeckeWeil.Money.scale 1024382199132 1 + HeckeWeil.Money.scale 1478310080000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q1731 + q1610 + q1614) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1614 _ q1799)
                                         have q1806 := fun (q1585 : q986 < q988) (q1586 : q178 < q997) (q1587 : q989 = q991) (q1588 : q992 = q993) (q1589 : q990 = q994) (q1590 : q182 = q183) (q1591 : q988 = q996)
                                           (q1592 : HeckeWeil.Money.scale 42853 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 3076 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) (q1593 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1594 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1595 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) (q1596 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 127 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1597 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) (q1598 : HeckeWeil.Money.scale 10000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q1599 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                           (q1600 : Real.log 1 = 0) (q1601 : q995 = -Real.log ε) (q1602 : q178 = q196) (q1603 : q10 = q198) => have q1620 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1615 (HeckeWeil.Money.payNeg _ _ _ _ q1619)
                                           (HeckeWeil.Money.weakenEq _ _ q1603) :); have q1626 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1624 (HeckeWeil.Money.payLeft _ _ _ q1614 _ q1625) (HeckeWeil.Money.flipEq _ _ q1602) :);
                                           have q1639 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1634 q1638 (HeckeWeil.Money.weakenEq _ _ q1601) :); have q1644 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1643 (@HeckeWeil.Money.payZero 61520000 _)
                                           (HeckeWeil.Money.weakenEq _ _ q1600) :); have q1654 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1645 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1648 q1653) (@HeckeWeil.Money.weakenEq _ _ q1597) :);
                                           have q1655 := (HeckeWeil.Money.stepLL _ _ _ q1639 (HeckeWeil.Money.stepLL _ _ _ q1644 q1654) :); have q1656 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1620 q1626) q1655 :);
                                           have q1666 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1652 _ q1658) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1664 q1665) (@HeckeWeil.Money.weakenEq _ _ q1596) :);
                                           have q1677 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1672 q1674) (HeckeWeil.Money.payRight _ _ _ q1671 _ q1676) (@HeckeWeil.Money.flipEq _ _ q1595) :);
                                           have q1686 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1683 q1685) (@HeckeWeil.Money.payLeft 30760000 _ _ q1681 _
                                           (@HeckeWeil.Money.payRight 30760000 q1670 q1632 q1682 _ q1673)) (@HeckeWeil.Money.flipEq _ _ q1594) :); have q1693 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@HeckeWeil.Money.payLeft 30760000 _ _ q1681 _ (@HeckeWeil.Money.payRight 30760000 _ q1632 q1682 _ (@HeckeWeil.Money.payLeft 30760000 q465 q415 q1631 _
                                           (HeckeWeil.Money.payRight _ _ _ q414 _ q510)))) q1692 (@HeckeWeil.Money.weakenEq _ _ q1593) :); have q1708 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1699
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1702 q1707) (HeckeWeil.Money.weakenEq _ _ q1591) :); have q1709 := (HeckeWeil.Money.stepLL _ _ _ q1686 (HeckeWeil.Money.stepLL _ _ _ q1693 q1708) :);
                                           have q1710 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1666 q1677) q1709 :); have q1715 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 30760000 _ q1698 _ q182
                                           (@HeckeWeil.Money.payRight 30760000 _ q1689 q1697 q182 (@HeckeWeil.Money.payLeft 30760000 _ q465 q1631 q182 q506))) q1714 (HeckeWeil.Money.weakenEq _ _ q1590) :);
                                           have q1724 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1718 q1723 (HeckeWeil.Money.weakenEq _ _ q1589) :); have q1728 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1722 q1727
                                           (HeckeWeil.Money.weakenEq _ _ q1588) :); have q1741 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1733 q1740 (HeckeWeil.Money.weakenEq _ _ q1587) :);
                                           have q1753 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1747 q1752 q1599 :); have q1754 := (HeckeWeil.Money.stepLT _ _ _ q1728 (HeckeWeil.Money.stepLT _ _ _ q1741 q1753) :);
                                           have q1755 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1715 q1724) q1754 :); have q1765 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1760 q1764 q1598 :);
                                           have q1779 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1772 q1778 q1592 :); have q1790 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1777 _ q1780) q1789 q1586 :);
                                           have q1795 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 30760000 _ _ q1786 q986 (@HeckeWeil.Money.payLeft 30760000 q1613 _ q1776 q986
                                           (@HeckeWeil.Money.payLeft 30760000 q1611 q1729 _ q986 q1725))) q1794 q1585 :); have q1805 := (fun (q1604 : q7 ≤ q167) => have q1801 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payLeft _ _ _ q1614 _ q1796) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1800 q1615) q1604 :); have q1802 := (HeckeWeil.Money.stepTT _ _ _ q1790
                                           (HeckeWeil.Money.stepTL _ _ _ q1795 q1801) :); have q1803 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1765 q1779) q1802 :); have q1804 := (HeckeWeil.Money.stepLT _ _ _
                                           (HeckeWeil.Money.stepLL _ _ _ q1656 q1710) (HeckeWeil.Money.stepTT _ _ _ q1755 q1803) :); (HeckeWeil.Money.crash _ q1804 :) :); (HeckeWeil.Money.refuteLe _ _ q1805 :)
                                         have q1807 := HeckeWeil.Money.protectCut _ q1584 (HeckeWeil.Money.protectCut _ q1806) (HeckeWeil.Money.protectCut _ q779)
                                         let q1814 := HeckeWeil.Money.scale 8 q796
                                         have q1815 := HeckeWeil.Money.payRight _ _ _ q1814 _ (@HeckeWeil.Money.payRight 4 _ _ q1000 q791 (@HeckeWeil.Money.payLeaf 4 4 q791))
                                         let q1816 := HeckeWeil.Money.scale 4 q799
                                         let q1817 := HeckeWeil.Money.scale 4 q177
                                         have q1818 := HeckeWeil.Money.payLeft _ _ _ (q828 + (q1816 + q1817)) _ q1815
                                         have q1819 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4 _ _ _ q796 (@HeckeWeil.Money.payLeft 4 q803 _ _ q796 (@HeckeWeil.Money.payLeaf 4 4 q796))) q1818
                                         have q1821 := HeckeWeil.Money.payLeft _ _ _ q1817 _ (HeckeWeil.Money.payLeaf 0 4 q799)
                                         let q1822 := HeckeWeil.Money.scale 8 q791
                                         have q1823 := HeckeWeil.Money.payRight _ _ _ (q1814 + (q1000 + q1822)) _ (HeckeWeil.Money.payRight _ _ _ q828 _ q1821)
                                         let q1824 := HeckeWeil.Money.scale 4 q797
                                         have q1825 := HeckeWeil.Money.payLeft _ _ _ (q1824 + (q837 + q1817)) _ (@HeckeWeil.Money.payRight 4 _ _ q1814 q175 (@HeckeWeil.Money.payLeft 4 q1000 _ q1822 q175 (@HeckeWeil.Money.payLeaf 4 4 q175)))
                                         have q1826 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4 _ _ _ q797 (@HeckeWeil.Money.payLeft 4 q828 _ _ q797 (@HeckeWeil.Money.payLeaf 0 4 q797))) q1825
                                         let q1828 := HeckeWeil.Money.scale 8 q175 + q1822
                                         let q1829 := q1814 + q1828
                                         have q1830 := HeckeWeil.Money.payRight _ _ _ q1829 _ (@HeckeWeil.Money.payRight 4 _ _ q1824 q177 (@HeckeWeil.Money.payRight 4 q844 q1817 q837 q177 (@HeckeWeil.Money.payLeaf 0 4 q177)))
                                         let q1833 := q803 + q1828
                                         let q1834 := q1824 + (q1816 + q844)
                                         have q1835 := HeckeWeil.Money.payScale 1 4 (q1833 + q1834) (q1829 + q1834) q796 (@HeckeWeil.Money.payLeft 4 _ q1829 _ q796 (@HeckeWeil.Money.payLeft 4 q803 q1814 q1828 q796
                                           (@HeckeWeil.Money.payLeaf 4 4 q796)))
                                         have q1836 := HeckeWeil.Money.payRight _ _ _ q1833 _ (@HeckeWeil.Money.payRight 1 _ _ q1824 q177 (@HeckeWeil.Money.payRight 1 q844 _ q1816 q177 (@HeckeWeil.Money.payLeaf 0 1 q177)))
                                         let q1838 := q1824 + (q1816 + HeckeWeil.Money.scale 1 q177)
                                         have q1839 := HeckeWeil.Money.payLeft _ _ _ q1838 _ (@HeckeWeil.Money.payRight 4 _ q1828 q803 q791 (@HeckeWeil.Money.payRight 4 _ q1822 _ q791 (@HeckeWeil.Money.payLeaf 4 4 q791)))
                                         let q1840 := HeckeWeil.Money.scale 4 q791
                                         let q1841 := q803 + (HeckeWeil.Money.scale 8 q175 + q1840)
                                         have q1842 := HeckeWeil.Money.payScale 2 2 (q1841 + q1838) (q1833 + q1838) q791 q1839
                                         have q1843 := HeckeWeil.Money.payRight _ _ _ q1841 _ (@HeckeWeil.Money.payRight 2 _ _ q1824 q177 (@HeckeWeil.Money.payRight 2 _ _ q1816 q177 (@HeckeWeil.Money.payLeaf 1 2 q177)))
                                         let q1845 := q1824 + (q1816 + HeckeWeil.Money.scale 3 q177)
                                         have q1846 := HeckeWeil.Money.payLeft _ _ _ q1845 _ (@HeckeWeil.Money.payRight 4 _ _ q803 q175 (@HeckeWeil.Money.payLeft 4 q1000 _ q1840 q175 (@HeckeWeil.Money.payLeaf 4 4 q175)))
                                         let q1847 := q803 + (q1000 + q1840)
                                         have q1848 := HeckeWeil.Money.payScale 1 4 (q1847 + q1845) (q1841 + q1845) q175 q1846
                                         have q1849 := HeckeWeil.Money.payRight _ _ _ q1847 _ (@HeckeWeil.Money.payRight 1 _ _ q1824 q177 (@HeckeWeil.Money.payRight 1 _ q1817 q1816 q177 (@HeckeWeil.Money.payLeaf 3 1 q177)))
                                         have q1854 := fun (q1808 : q797 = q797) (q1809 : q799 = q799) (q1810 : q177 < q799) (q1811 : q803 ≤ q177) (q1812 : q999 ≤ q177) => have q1820 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@HeckeWeil.Money.payRight 4 _ _ _ q797 (@HeckeWeil.Money.payLeft 4 q828 _ _ q797 (@HeckeWeil.Money.payLeaf 0 4 q797))) q1819 (HeckeWeil.Money.weakenEq _ _ q1808) :);
                                           have q1827 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1823 q1826 (HeckeWeil.Money.weakenEq _ _ q1809) :); have q1831 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1830
                                           (@HeckeWeil.Money.payRight 4 _ _ q1829 q799 (@HeckeWeil.Money.payRight 4 _ _ q1824 q799 (@HeckeWeil.Money.payLeft 4 q837 q1816 q844 q799 (HeckeWeil.Money.payLeaf 0 4 q799)))) q1810 :);
                                           have q1832 := (HeckeWeil.Money.stepLT _ _ _ q1820 (HeckeWeil.Money.stepLT _ _ _ q1827 q1831) :); have q1837 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1835 q1836 q1811 :);
                                           have q1844 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1842 q1843 q1812 :); have q1853 := (fun (q1813 : q1000 ≤ q177) => have q1850 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1848 q1849 q1813 :);
                                           have q1851 := (HeckeWeil.Money.stepLL _ _ _ q1837 (HeckeWeil.Money.stepLL _ _ _ q1844 q1850) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ q1832 q1851) :) :);
                                           (HeckeWeil.Money.refuteLe _ _ q1853 :)
                                         let q1870 := HeckeWeil.Money.scale 5000 (Real.log R)
                                         have q1871 := HeckeWeil.Money.payLeft _ _ _ q1870 _ (HeckeWeil.Money.payLeaf 5000 5000 (Real.log 1))
                                         have q1872 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69345000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1871
                                         let q1873 := HeckeWeil.Money.scale 5000 q178
                                         let q1874 := q1873 + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
                                         let q1875 := HeckeWeil.Money.scale 5000 q992
                                         let q1876 := HeckeWeil.Money.scale 5000 q990
                                         let q1877 := HeckeWeil.Money.scale 5000 q986 + q1876
                                         let q1878 := q1875 + q1877
                                         let q1879 := q1874 + q1878
                                         let q1880 := HeckeWeil.Money.scale 5000 q989
                                         let q1881 := HeckeWeil.Money.scale 5000 (Real.log ε) + q1880
                                         let q1882 := HeckeWeil.Money.scale 5000 q185
                                         let q1883 := HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1882
                                         let q1884 := q1881 + q1883
                                         let q1885 := HeckeWeil.Money.scale 5000 q176
                                         let q1886 := q1885 + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         let q1887 := q1886 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q1888 := HeckeWeil.Money.payLeft _ _ _ (q1884 + q1887) _ (HeckeWeil.Money.payLeft _ _ _ q1879 _ q1872)
                                         have q1889 := HeckeWeil.Money.payLeaf 5000 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))
                                         have q1890 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1889
                                         have q1891 := HeckeWeil.Money.payRight _ _ _ q1884 _ (HeckeWeil.Money.payRight _ _ _ q1886 _ q1890)
                                         let q1892 := HeckeWeil.Money.scale 10000 (Real.log 1) + q1870
                                         let q1893 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69345000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1892
                                         let q1894 := q1893 + q1879
                                         have q1895 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1894 _ q1891)
                                         have q1896 := HeckeWeil.Money.payLeft _ _ _ q1887 _ (@HeckeWeil.Money.payRight 5000 q1883 _ q1881 _ (@HeckeWeil.Money.payLeft 5000 _ _ q1882 _ (@HeckeWeil.Money.payLeaf 5000 5000 _)))
                                         let q1897 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69345000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 5000 (Real.log 1) + q1870) + q1879
                                         have q1899 := HeckeWeil.Money.payLeaf 0 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         have q1900 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ (HeckeWeil.Money.payRight _ _ _ q1885 _ q1899)
                                         let q1901 := HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q1882
                                         let q1902 := q1881 + q1901
                                         have q1903 := HeckeWeil.Money.payRight _ _ _ q1897 _ (HeckeWeil.Money.payRight _ _ _ q1902 _ q1900)
                                         have q1904 := HeckeWeil.Money.payLeaf 0 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
                                         have q1905 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1904
                                         have q1906 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q1905
                                         let q1907 := q1885 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                         have q1908 := HeckeWeil.Money.payRight _ _ _ q1902 _ (HeckeWeil.Money.payRight _ _ _ q1907 _ q1906)
                                         have q1909 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1894 _ q1908)
                                         have q1910 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 5000 q1897 q1894 _ _ (HeckeWeil.Money.payLeft _ _ _ q1879 _ q1872)) q1909
                                         have q1912 := HeckeWeil.Money.payLeaf 69315000 30000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1913 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q1912
                                         have q1914 := HeckeWeil.Money.payLeft _ _ _ q1879 _ (HeckeWeil.Money.payLeft _ _ _ q1892 _ q1913)
                                         let q1915 := q1902 + (q1907 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))
                                         let q1916 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69315000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1892
                                         let q1917 := q1916 + q1879
                                         have q1918 := HeckeWeil.Money.payScale 5000 6 (q1917 + q1915) (q1894 + q1915) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1915 _ q1914)
                                         have q1919 := HeckeWeil.Money.payLeaf 0 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
                                         have q1920 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q1919
                                         have q1921 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q1920
                                         have q1922 := HeckeWeil.Money.payRight _ _ _ q1902 _ (HeckeWeil.Money.payRight _ _ _ q1907 _ q1921)
                                         have q1923 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1918 (HeckeWeil.Money.payRight _ _ _ q1894 _ q1922)
                                         have q1924 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1904
                                         have q1925 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q1924
                                         have q1926 := HeckeWeil.Money.payRight _ _ _ q1902 _ (HeckeWeil.Money.payRight _ _ _ q1907 _ q1925)
                                         have q1929 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1889
                                         have q1930 := HeckeWeil.Money.payRight _ _ _ q1902 _ (HeckeWeil.Money.payRight _ _ _ q1907 _ q1929)
                                         have q1931 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q1919
                                         have q1932 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q1931
                                         have q1933 := HeckeWeil.Money.payRight _ _ _ q1902 _ (HeckeWeil.Money.payRight _ _ _ q1907 _ q1932)
                                         let q1934 := q1907 + (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         let q1935 := q1902 + q1934
                                         let q1936 := q1917 + q1935
                                         have q1937 := HeckeWeil.Money.payScale 5000 1 (q1917 + (q1902 + (q1907 + (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))))) q1936 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
                                           (HeckeWeil.Money.payRight _ _ _ q1917 _ q1933)
                                         have q1938 := HeckeWeil.Money.payLeaf 5000 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
                                         have q1939 := HeckeWeil.Money.payLeft 5000 q1874 (q1873 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) q1878 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
                                           (HeckeWeil.Money.payRight _ _ _ q1873 _ q1938)
                                         have q1940 := HeckeWeil.Money.payLeft _ _ _ q1935 _ (HeckeWeil.Money.payRight _ _ _ q1916 _ q1939)
                                         have q1942 := HeckeWeil.Money.payLeaf 69315000 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q1943 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q1942
                                         have q1944 := HeckeWeil.Money.payLeft _ _ _ q1879 _ (HeckeWeil.Money.payLeft _ _ _ q1892 _ q1943)
                                         have q1945 := HeckeWeil.Money.payScale 5000 4 q1936 (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69335000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1892 + q1879 + q1935) (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1935 _ q1944)
                                         have q1946 := HeckeWeil.Money.payLeft _ _ _ q1870 _ (HeckeWeil.Money.payLeaf 10000 5000 (Real.log 1))
                                         have q1947 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69335000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1946
                                         have q1948 := HeckeWeil.Money.payLeft _ _ _ q1935 _ (HeckeWeil.Money.payLeft _ _ _ q1879 _ q1947)
                                         have q1950 := HeckeWeil.Money.payLeft _ _ _ q1934 _ (@HeckeWeil.Money.payRight 5000 _ q1901 q1881 q185 (@HeckeWeil.Money.payRight 5000 q275 q1882 _ q185 (@HeckeWeil.Money.payLeaf 0 5000 q185)))
                                         let q1951 := HeckeWeil.Money.scale 15000 (Real.log 1) + q1870
                                         let q1952 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69335000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1951
                                         let q1953 := q1952 + q1879
                                         have q1954 := HeckeWeil.Money.payLeft _ _ _ q1880 _ (HeckeWeil.Money.payLeaf 5000 5000 (Real.log ε))
                                         let q1955 := HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q275
                                         have q1956 := HeckeWeil.Money.payLeft _ _ _ q1934 _ (HeckeWeil.Money.payLeft _ _ _ q1955 _ q1954)
                                         have q1957 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 5000 5000 (Real.log R))
                                         have q1958 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69335000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1957
                                         let q1959 := HeckeWeil.Money.scale 10000 (Real.log ε) + q1880
                                         let q1960 := q1959 + q1955
                                         have q1961 := HeckeWeil.Money.payLeft _ _ _ (q1960 + q1934) _ (HeckeWeil.Money.payLeft _ _ _ q1879 _ q1958)
                                         have q1962 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1953 _ q1956) q1961
                                         have q1964 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 0 5000 q176)
                                         have q1965 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q1964
                                         let q1966 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69335000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 15000 (Real.log 1) + HeckeWeil.Money.scale 10000
                                           (Real.log R))
                                         let q1967 := q1966 + q1879
                                         have q1968 := HeckeWeil.Money.payRight _ _ _ q1967 _ (HeckeWeil.Money.payRight _ _ _ q1960 _ q1965)
                                         have q1969 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ (HeckeWeil.Money.payRight _ _ _ q499 _ q1899)
                                         have q1970 := HeckeWeil.Money.payRight _ _ _ q1967 _ (HeckeWeil.Money.payRight _ _ _ q1960 _ q1969)
                                         have q1971 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ (HeckeWeil.Money.payLeaf 0 5000 q185)
                                         let q1972 := q499 + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                         have q1973 := HeckeWeil.Money.payLeft _ _ _ q1972 _ (HeckeWeil.Money.payRight _ _ _ q1959 _ q1971)
                                         have q1974 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1970 (HeckeWeil.Money.payRight _ _ _ q1967 _ q1973)
                                         have q1977 := HeckeWeil.Money.payRight _ _ _ q1966 _ (@HeckeWeil.Money.payRight 5000 _ q1878 q1874 q992 (@HeckeWeil.Money.payLeft 5000 q1144 q1875 q1877 q992 (@HeckeWeil.Money.payLeaf 0 5000 q992)))
                                         have q1978 := HeckeWeil.Money.payLeft _ _ _ (q1959 + q1901 + q1972) _ q1977
                                         have q1979 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 5000 _ _ _ _ (@HeckeWeil.Money.payLeft 5000 q1902 _ q1972 _
                                           (@HeckeWeil.Money.payLeft 5000 q1881 q1959 q1901 _ q1954))) q1978
                                         have q1980 := HeckeWeil.Money.payRight _ _ _ q1874 _ (@HeckeWeil.Money.payRight 5000 q1877 _ q1144 q990 (@HeckeWeil.Money.payRight 5000 q1876 _ _ q990 (@HeckeWeil.Money.payLeaf 5000 5000 q990)))
                                         let q1981 := q1902 + q1972
                                         have q1982 := HeckeWeil.Money.payLeft _ _ _ q1981 _ (HeckeWeil.Money.payRight _ _ _ q1966 _ q1980)
                                         let q1984 := HeckeWeil.Money.scale 10000 q990
                                         have q1985 := HeckeWeil.Money.payLeft _ _ _ q1984 _ (HeckeWeil.Money.payLeaf 0 5000 q986)
                                         have q1986 := HeckeWeil.Money.payRight _ _ _ q1874 _ (HeckeWeil.Money.payRight _ _ _ q1144 _ q1985)
                                         have q1987 := HeckeWeil.Money.payLeft _ _ _ q1981 _ (HeckeWeil.Money.payRight _ _ _ q1952 _ q1986)
                                         have q1988 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1987 (@HeckeWeil.Money.payLeft 5000 _ _ q1981 _ (@HeckeWeil.Money.payLeft 5000 q1952 q1966 _ _ q1958))
                                         have q1989 := HeckeWeil.Money.payLeft _ _ _ (q1158 + q1984) _ (HeckeWeil.Money.payLeaf 0 5000 q992)
                                         have q1990 := HeckeWeil.Money.payRight _ _ _ q1952 _ (HeckeWeil.Money.payRight _ _ _ q1874 _ q1989)
                                         have q1992 := HeckeWeil.Money.payLeaf 5000 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))
                                         have q1993 := HeckeWeil.Money.payRight _ _ _ q1881 _ (HeckeWeil.Money.payLeft _ _ _ q1882 _ q1992)
                                         let q1994 := q1875 + (q1158 + q1876)
                                         let q1995 := q1874 + q1994
                                         let q1996 := q1952 + q1995
                                         have q1997 := HeckeWeil.Money.payRight _ _ _ q1996 _ (HeckeWeil.Money.payLeft _ _ _ q1972 _ q1993)
                                         have q1998 := HeckeWeil.Money.payRight _ _ _ q1158 _ (HeckeWeil.Money.payLeaf 5000 5000 q990)
                                         have q1999 := HeckeWeil.Money.payRight 5000 (q1158 + q1876) (q1158 + q1984) q1875 q990 q1998
                                         have q2000 := HeckeWeil.Money.payRight _ _ _ q1952 _ (HeckeWeil.Money.payRight _ _ _ q1874 _ q1999)
                                         have q2001 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1997 (HeckeWeil.Money.payLeft _ _ _ q1981 _ q2000)
                                         have q2002 := HeckeWeil.Money.payLeft _ _ _ q1972 _ (@HeckeWeil.Money.payLeft 5000 q1881 _ q1883 q989 (@HeckeWeil.Money.payRight 5000 q1880 _ _ q989 (@HeckeWeil.Money.payLeaf 5000 5000 q989)))
                                         have q2004 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 69335000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 48045692 1)
                                         have q2005 := HeckeWeil.Money.payLeft _ _ _ q1995 _ (HeckeWeil.Money.payLeft _ _ _ q1951 _ q2004)
                                         let q2006 := HeckeWeil.Money.scale 5000 (Real.log ε) + HeckeWeil.Money.scale 10000 q989 + q1883 + q1972
                                         let q2007 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 69335000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1951 + q1995 + q2006
                                         have q2008 := HeckeWeil.Money.payScale 6932 6931 q2007 (q1996 + q2006) 1 (HeckeWeil.Money.payLeft _ _ _ q2006 _ q2005)
                                         have q2009 := HeckeWeil.Money.payLeaf 69335000 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q2010 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q2009
                                         have q2011 := HeckeWeil.Money.payLeft _ _ _ q1995 _ (HeckeWeil.Money.payLeft _ _ _ q1951 _ q2010)
                                         let q2012 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 138655000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1951 + q1995 + q2006
                                         have q2013 := HeckeWeil.Money.payScale 6932 10000 q2007 q2012 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q2006 _ q2011)
                                         have q2016 := HeckeWeil.Money.payLeaf 69345000 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q2017 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q2016
                                         have q2018 := HeckeWeil.Money.payLeft _ _ _ q1995 _ (HeckeWeil.Money.payLeft _ _ _ q1951 _ q2017)
                                         let q2019 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 69345000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1951 + q1995 + q2006
                                         have q2020 := HeckeWeil.Money.payScale 6931 10000 q2019 q2012 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q2006 _ q2018)
                                         have q2021 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 69345000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 48045692 1)
                                         have q2022 := HeckeWeil.Money.payLeft _ _ _ q1995 _ (HeckeWeil.Money.payLeft _ _ _ q1951 _ q2021)
                                         let q2023 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69345000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1951 + q1995
                                         have q2024 := HeckeWeil.Money.payScale 6931 6932 q2019 (q2023 + q2006) 1 (HeckeWeil.Money.payLeft _ _ _ q2006 _ q2022)
                                         have q2026 := HeckeWeil.Money.payLeaf 69340000 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                         have q2027 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q2026
                                         have q2028 := HeckeWeil.Money.payLeft _ _ _ q1995 _ (HeckeWeil.Money.payLeft _ _ _ q1951 _ q2027)
                                         let q2029 := q1884 + q1972
                                         let q2030 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69340000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1951
                                         have q2031 := HeckeWeil.Money.payScale 5000 1 (q2030 + q1995 + q2029) (q2023 + q2029) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2028)
                                         have q2032 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2031 (HeckeWeil.Money.payRight _ _ _ q2023 _ q2002)
                                         have q2033 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 5000 5000 q178)
                                         have q2034 := HeckeWeil.Money.payRight _ _ _ q2030 _ (HeckeWeil.Money.payLeft _ _ _ q1994 _ q2033)
                                         have q2036 := HeckeWeil.Money.payRight _ _ _ q2023 _ (@HeckeWeil.Money.payRight 5000 q1972 _ q1884 q176 (@HeckeWeil.Money.payLeft 5000 _ q1886 _ q176 (@HeckeWeil.Money.payLeft 5000 q499 q1885 _ q176
                                           (HeckeWeil.Money.payLeaf 0 5000 q176))))
                                         have q2038 := HeckeWeil.Money.payLeft _ _ _ q1876 _ (HeckeWeil.Money.payLeaf 0 5000 q986)
                                         have q2039 := HeckeWeil.Money.payRight _ _ _ q1874 _ (HeckeWeil.Money.payRight _ _ _ q1875 _ q2038)
                                         have q2040 := HeckeWeil.Money.payRight 5000 q1995 q1879 q1893 q986 q2039
                                         let q2041 := q1884 + (q1886 + (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + (HeckeWeil.Money.scale 5000 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))))
                                         have q2046 := fun (q1855 : Real.log 1 ≤ q986) (q1856 : q997 ≤ q178) (q1857 : q989 = q991) (q1858 : q992 = q993) (q1859 : q990 = q994) (q1860 : q176 = q186) (q1861 : q185 = q188) (q1862 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1863 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) (q1864 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (q1865 : Real.log
                                           (HeckeWeil.Money.NormLemma.qp 0 999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) (q1866 : Real.log (HeckeWeil.Money.NormLemma.qp 0 249999) = Real.log 1 + -Real.log
                                           (HeckeWeil.Money.NormLemma.qp 249999 0)) (q1867 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                           (q1868 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q1898 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1888 q1895) (HeckeWeil.Money.payRight _ _ _ q1897 _ q1896) (@HeckeWeil.Money.flipEq _ _ q1866) :); have q1911 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1903 q1910
                                           (@HeckeWeil.Money.weakenEq _ _ q1865) :); have q1927 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1923 (HeckeWeil.Money.payRight _ _ _ q1917 _ q1926) (@HeckeWeil.Money.flipEq _ _ q1864) :);
                                           have q1928 := (HeckeWeil.Money.stepLL _ _ _ q1898 (HeckeWeil.Money.stepLL _ _ _ q1911 q1927) :); have q1941 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1917 _ q1930)
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1937 q1940) (@HeckeWeil.Money.weakenEq _ _ q1863) :); have q1949 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1940 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1945 q1948)
                                           (@HeckeWeil.Money.weakenEq _ _ q1862) :); have q1963 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1953 _ q1950) q1962 (HeckeWeil.Money.weakenEq _ _ q1861) :);
                                           have q1975 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1968 q1974 (HeckeWeil.Money.weakenEq _ _ q1860) :); have q1976 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1941 q1949)
                                           (HeckeWeil.Money.stepLL _ _ _ q1963 q1975) :); have q1983 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1979 q1982 (HeckeWeil.Money.flipEq _ _ q1859) :);
                                           have q1991 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1988 (HeckeWeil.Money.payLeft _ _ _ q1981 _ q1990) (HeckeWeil.Money.flipEq _ _ q1858) :); have q2003 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2001
                                           (HeckeWeil.Money.payRight _ _ _ q1996 _ q2002) (HeckeWeil.Money.flipEq _ _ q1857) :); have q2014 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2008 q2013 q1868 :);
                                           have q2015 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1983 q1991) (HeckeWeil.Money.stepLT _ _ _ q2003 q2014) :);
                                           have q2025 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2020 q2024 q1867 :); have q2035 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2032 (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2034) q1856 :);
                                           have q2042 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 5000 _ q2023 _ _ (@HeckeWeil.Money.payLeft 5000 q1893 _ q1995 _ (@HeckeWeil.Money.payRight 5000 q1892 q1951 _ _ q1946)))
                                           (HeckeWeil.Money.payLeft _ _ _ q2041 _ q2040) q1855 :); have q2045 := (fun (q1869 : q178 ≤ q180) => have q2037 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2034)
                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2031 q2036) q1869 :); have q2043 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q2025 q2035) (HeckeWeil.Money.stepLL _ _ _ q2037 q2042) :);
                                           have q2044 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1928 q1976) (HeckeWeil.Money.stepTT _ _ _ q2015 q2043) :); (HeckeWeil.Money.crash _ q2044 :) :);
                                           (HeckeWeil.Money.refuteLe _ _ q2045 :)
                                         let q2048 := -q987
                                         let q2049 : ℝ := Int.cast ⌊q2048⌋
                                         let q2050 := -q2049
                                         let q2051 := max q2050 0
                                         have q2057 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q788) _ (HeckeWeil.Money.payLeaf 1 1 q987)
                                         have q2058 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ q2057
                                         let q2059 := HeckeWeil.Money.scale 1 q2048
                                         let q2060 := HeckeWeil.Money.scale 1 q2049
                                         let q2061 := HeckeWeil.Money.scale 1 q2050
                                         let q2062 := HeckeWeil.Money.scale 1 q2051
                                         let q2063 := q2061 + q2062
                                         let q2064 := q2059 + q2060 + q2063
                                         have q2065 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2064 _ q2058)
                                         let q2066 := HeckeWeil.Money.scale 2 q987
                                         let q2067 := HeckeWeil.Money.scale 1 1 + (HeckeWeil.Money.scale 1 q788 + q2066)
                                         have q2068 := HeckeWeil.Money.payRight _ _ _ q2067 _ (@HeckeWeil.Money.payLeft 1 _ _ q2063 q2048 (@HeckeWeil.Money.payLeft 1 q2059 _ q2060 q2048 (@HeckeWeil.Money.payLeaf 1 1 q2048)))
                                         have q2070 := HeckeWeil.Money.payLeft _ _ _ q2062 _ (HeckeWeil.Money.payLeaf 0 1 q2050)
                                         let q2071 := HeckeWeil.Money.scale 2 q2048
                                         have q2072 := HeckeWeil.Money.payRight _ _ _ (q2071 + q2060) _ q2070
                                         have q2073 := HeckeWeil.Money.payRight _ _ _ q2071 _ (HeckeWeil.Money.payLeaf 0 1 q2049)
                                         let q2074 := HeckeWeil.Money.scale 0 q2050
                                         have q2075 := HeckeWeil.Money.payLeft _ _ _ (q2074 + q2062) _ q2073
                                         have q2076 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q2067 _ q2075)
                                         have q2078 := HeckeWeil.Money.payRight _ _ _ q2074 _ (HeckeWeil.Money.payLeaf 0 1 q2051)
                                         let q2079 := q2071 + HeckeWeil.Money.scale 0 q2049
                                         have q2080 := HeckeWeil.Money.payRight _ _ _ q2067 _ (HeckeWeil.Money.payRight _ _ _ q2079 _ q2078)
                                         have q2083 := HeckeWeil.Money.payLeft _ _ _ q2066 _ (HeckeWeil.Money.payLeaf 0 1 q788)
                                         have q2084 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q2083
                                         have q2085 := HeckeWeil.Money.payLeft _ _ _ (q2079 + (q2061 + HeckeWeil.Money.scale 0 q2051)) _ q2084
                                         have q2086 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2085 (@HeckeWeil.Money.payLeft 1 _ q2067 _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                         have q2088 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q788) _ (HeckeWeil.Money.payLeaf 1 1 q987)
                                         have q2089 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q2088
                                         let q2090 := q2079 + q2063
                                         let q2091 := HeckeWeil.Money.scale 1 q987
                                         have q2092 := HeckeWeil.Money.payLeft _ _ _ q2091 _ (HeckeWeil.Money.payLeaf 0 1 q788)
                                         have q2093 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q2092
                                         let q2095 := HeckeWeil.Money.scale 1 q788 + q2091
                                         let q2096 := HeckeWeil.Money.scale 0 1 + q2095
                                         have q2097 := HeckeWeil.Money.payRight _ _ _ q2096 _ (@HeckeWeil.Money.payLeft 1 _ q2079 q2063 q2048 (@HeckeWeil.Money.payLeft 1 q2059 q2071 _ q2048 (@HeckeWeil.Money.payLeaf 1 1 q2048)))
                                         have q2098 := HeckeWeil.Money.payRight _ _ _ q2059 _ (HeckeWeil.Money.payLeaf 0 1 q2049)
                                         have q2099 := HeckeWeil.Money.payRight _ _ _ q2096 _ (HeckeWeil.Money.payLeft _ _ _ q2063 _ q2098)
                                         have q2100 := HeckeWeil.Money.payLeft _ _ _ q2095 _ (HeckeWeil.Money.payLeaf 0 1 1)
                                         have q2101 := HeckeWeil.Money.payLeft 1 q2096 (HeckeWeil.Money.scale 1 1 + q2095) q2064 1 q2100
                                         have q2106 := fun (q2047 : q2051 = q2050) (q2052 : q788 + 1 ≤ q2051) (q2053 : q2050 = q2050) (q2054 : q2048 < q2049 + 1) (q2055 : q2048 = q2048) =>
                                           have q2069 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2065 q2068 (HeckeWeil.Money.flipEq _ _ q2055) :); have q2077 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (HeckeWeil.Money.payRight _ _ _ q2067 _ q2072) q2076 (HeckeWeil.Money.weakenEq _ _ q2053) :); have q2081 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2080 (@HeckeWeil.Money.payRight 1 _ _ q2067 q2050
                                           (@HeckeWeil.Money.payRight 1 _ _ q2079 q2050 (@HeckeWeil.Money.payLeft 1 q2074 q2061 _ q2050 (HeckeWeil.Money.payLeaf 0 1 q2050)))) (HeckeWeil.Money.weakenEq _ _ q2047) :);
                                           have q2082 := (HeckeWeil.Money.stepLL _ _ _ q2069 (HeckeWeil.Money.stepLL _ _ _ q2077 q2081) :); have q2087 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2086 (@HeckeWeil.Money.payRight 1 _ _ _ q2051
                                           (@HeckeWeil.Money.payRight 1 _ q2063 q2079 q2051 (@HeckeWeil.Money.payRight 1 _ q2062 q2061 q2051 (HeckeWeil.Money.payLeaf 0 1 q2051)))) q2052 :);
                                           have q2102 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2097 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2099 q2101) q2054 :); have q2105 := (fun (q2056 : q987 ≤ q788) =>
                                           have q2094 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2090 _ q2089) (HeckeWeil.Money.payLeft _ _ _ q2090 _ q2093) q2056 :);
                                           have q2103 := (HeckeWeil.Money.stepLT _ _ _ q2087 (HeckeWeil.Money.stepLT _ _ _ q2094 q2102) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q2082 q2103) :) :);
                                           (HeckeWeil.Money.refuteLe _ _ q2105 :)
                                         let q2113 := HeckeWeil.Money.scale 0 ε⁻¹ + q2091
                                         let q2114 := q2059 + (q2060 + q2061)
                                         let q2115 := q2113 + q2114
                                         let q2116 := HeckeWeil.Money.scale 128 ε⁻¹ + q2091
                                         have q2117 := HeckeWeil.Money.payScale 1 128 q2115 (q2116 + q2114) (ε⁻¹) (@HeckeWeil.Money.payLeft 128 _ _ _ _ (@HeckeWeil.Money.payLeft 128 _ _ q2091 _ (@HeckeWeil.Money.payLeaf 0 128 _)))
                                         let q2120 := HeckeWeil.Money.scale 0 q2048
                                         have q2121 := HeckeWeil.Money.payRight _ _ _ q2120 _ (@HeckeWeil.Money.payLeft 1 q2060 _ q2061 q2049 (@HeckeWeil.Money.payLeaf 1 1 q2049))
                                         have q2122 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2121)
                                         have q2123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q2049) _ (HeckeWeil.Money.payLeaf 1 1 q2050)
                                         have q2124 := HeckeWeil.Money.payRight _ _ _ q2113 _ (HeckeWeil.Money.payRight _ _ _ q2120 _ q2123)
                                         let q2127 := HeckeWeil.Money.scale 2 q2050
                                         have q2128 := HeckeWeil.Money.payLeft _ _ _ q2127 _ (HeckeWeil.Money.payLeaf 1 1 q2049)
                                         have q2129 := HeckeWeil.Money.payRight _ _ _ q2113 _ (HeckeWeil.Money.payRight _ _ _ q2120 _ q2128)
                                         let q2131 := q2059 + (q2060 + q2127)
                                         have q2132 := HeckeWeil.Money.payLeft _ _ _ q2091 _ (HeckeWeil.Money.payLeaf 0 128 (ε⁻¹))
                                         have q2134 := HeckeWeil.Money.payRight _ _ _ q2116 _ (@HeckeWeil.Money.payRight 1 _ _ q2059 q2050 (@HeckeWeil.Money.payRight 1 q2061 q2127 q2060 q2050 (HeckeWeil.Money.payLeaf 1 1 q2050)))
                                         have q2139 := fun (q2107 : q2091 = HeckeWeil.Money.scale 128 ε⁻¹) (q2108 : q2048 = q2048) (q2109 : q2050 = q2050) (q2110 : q2049 ≤ q2048) (q2111 : 0 < ε⁻¹) =>
                                           have q2118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2117 (@HeckeWeil.Money.payScale 1 1 q2115 _ q987 (@HeckeWeil.Money.payLeft 1 q2113 _ q2114 q987 (@HeckeWeil.Money.payRight 1 q2091 q2066 _ q987
                                           (HeckeWeil.Money.payLeaf 1 1 q987)))) (HeckeWeil.Money.flipEq _ _ q2107) :); have q2119 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q2114 _ q2048
                                           (@HeckeWeil.Money.payLeft 1 _ q2059 _ q2048 (@HeckeWeil.Money.payLeaf 0 1 q2048))) (@HeckeWeil.Money.payNeg 1 _ _ q987 (@HeckeWeil.Money.payLeft 1 q2113 _ _ q987
                                           (@HeckeWeil.Money.payRight 1 q2091 q2066 _ q987 (HeckeWeil.Money.payLeaf 1 1 q987)))) (HeckeWeil.Money.weakenEq _ _ q2108) :); have q2125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2122 q2124
                                           (HeckeWeil.Money.flipEq _ _ q2109) :); have q2126 := (HeckeWeil.Money.stepLL _ _ _ q2118 (HeckeWeil.Money.stepLL _ _ _ q2119 q2125) :); have q2130 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2129
                                           (@HeckeWeil.Money.payRight 1 _ _ q2113 q2048 (@HeckeWeil.Money.payLeft 1 q2120 q2059 _ q2048 (@HeckeWeil.Money.payLeaf 0 1 q2048))) q2110 :); have q2133 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (HeckeWeil.Money.payZero 128 (q2113 + q2131)) (HeckeWeil.Money.payLeft _ _ _ q2131 _ q2132) q2111 :); have q2138 := (fun (q2112 : q2050 < 0) =>
                                           have q2135 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2134 (@HeckeWeil.Money.payZero 1 _) q2112 :); have q2136 := (HeckeWeil.Money.stepLT _ _ _ q2130 (HeckeWeil.Money.stepTT _ _ _ q2133 q2135) :);
                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q2126 q2136) :) :); (HeckeWeil.Money.refuteLt _ _ q2138 :)
                                         have q2140 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame ε) he
                                         have q2141 := HeckeWeil.Money.protectCut _ q2139 (HeckeWeil.Money.DB.mulScale 127 0 (ε⁻¹)) (HeckeWeil.Money.NormLemma.rr q2048) (HeckeWeil.Money.NormLemma.rr q2050)
                                           (HeckeWeil.Money.DB.floorA q2048) q2140
                                         have q2142 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 127) (HeckeWeil.Money.NormLemma.rr (ε⁻¹))
                                         have q2143 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 128 ε) q2142
                                         have q2144 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q2143)
                                         have q2145 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil (128 / ε)) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q2144)
                                         have q2146 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q2145 (HeckeWeil.Money.NormLemma.rr 0)
                                         have q2147 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil (128 / ε)) q2146
                                         have q2148 := HeckeWeil.Money.Translate.n_gap _ _ _ _ (HeckeWeil.Money.NormLemma.rr q788) q2147 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.n_lt _ _ q788 q2051
                                           (HeckeWeil.Money.NormLemma.rr q788) q2147) (@Fin.isLt _ j))
                                         have q2149 := HeckeWeil.Money.protectCut _ q2106 (HeckeWeil.Money.DB.maxL _ _ q2141) q2148 (HeckeWeil.Money.NormLemma.rr q2050) (HeckeWeil.Money.DB.floorB q2048) (HeckeWeil.Money.NormLemma.rr q2048)
                                         have q2150 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 127 0 (ε⁻¹)) q2140
                                         have q2151 := HeckeWeil.Money.LogConst.splitLog 249999 15624 1 15 rfl
                                         let q2159 := HeckeWeil.Money.scale 1 q10 + q26
                                         have q2160 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q2159) (HeckeWeil.Money.scale 2 (Real.log
                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q2159) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                           (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                         have q2161 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2160 (@HeckeWeil.Money.payRight 1 q2159 q27 _ q10 (@HeckeWeil.Money.payLeft 1 _ q15 q26 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
                                         have q2165 := fun (q1 : ¬r j + b ≤ 1 / (4 * Nat.cast n)) => have q902 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q901 q1) :); have q2152 := (HeckeWeil.Money.protectCut _ q1242
                                           (HeckeWeil.Money.protectCut _ q1272 q1807) (HeckeWeil.Money.protectCut _ q1854) (HeckeWeil.Money.protectCut _ q2046) q2149 (HeckeWeil.Money.DB.maxL _ _ q165)
                                           (HeckeWeil.Money.protectCut _ q912 q984 q785) q785 (HeckeWeil.Money.protectCut _ q36 q86) (HeckeWeil.Money.DB.mulLogP _ _ q86) (HeckeWeil.Money.DB.mulLogP _ _ q2150)
                                           (HeckeWeil.Money.DB.mulLogP _ _ q780) q781 (HeckeWeil.Money.relax _ _ he) q85 (HeckeWeil.Money.relax _ _ hR) (HeckeWeil.Money.DB.logPosLe _ _ hR hR') q782
                                           (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl) q2151 q783 (HeckeWeil.Money.LogConst.splitLog 127 1 7 0 rfl)
                                           (HeckeWeil.Money.LogConst.ratLog 0 999999) (HeckeWeil.Money.LogConst.ratLog 0 249999) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q902 (Real.log_inv ε)
                                           (HeckeWeil.Money.NormLemma.rr q799) (HeckeWeil.Money.NormLemma.rr q797) (Real.log_inv q32) (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.DB.floorB q3) (HeckeWeil.Money.NormLemma.rr q3)
                                           (Real.log_inv R) HeckeWeil.Money.DB.onePos :); have q2153 := (HeckeWeil.Money.protectCut _ q866 (HeckeWeil.Money.DB.mulScale 0 249999 q790) (HeckeWeil.Money.NormLemma.rr q797)
                                           (HeckeWeil.Money.NormLemma.rr q799) q902 q904 (HeckeWeil.Money.protectCut _ q912 q984 q785) q2152 :); have q2154 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q177) _
                                           (HeckeWeil.Money.scale 2 q175) _ (@HeckeWeil.Money.Bridge.dyadic _ q175 q176 (@HeckeWeil.Money.Bridge.right q175) 1) q785 q2153 :); have q2155 := (HeckeWeil.Money.protectCut _ q348 q784 q2154
                                           (HeckeWeil.Money.DB.mulLogP _ _ q86) (HeckeWeil.Money.DB.mulLogP _ _ q780) q781 (HeckeWeil.Money.DB.logPosLt _ _ he he') q782 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) q783
                                           (HeckeWeil.Money.LogConst.ratLog 0 999999) Real.log_one (Real.log_inv q32) (Real.log_inv R) :); have q2156 := (HeckeWeil.Money.protectCut _ q172 q2155 (HeckeWeil.Money.protectCut _ q36 q86) :);
                                           have q2157 := (HeckeWeil.Money.protectCut _ q139 (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.DB.maxL _ _ q165) q2156 (HeckeWeil.Money.DB.floorB q3) :);
                                           have q2158 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q6) _ (HeckeWeil.Money.scale 2 1) _ q30 (HeckeWeil.Money.protectCut _ q36 q86) q2157 :);
                                           have q2162 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2161 (@HeckeWeil.Money.payRight 1 q2159 _ _ q7 (@HeckeWeil.Money.payRight 1 q26 _ _ q7 q24)) q2155 :); have q2163 := (HeckeWeil.Money.stepLT _ _ _
                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q25 q29 q2158) q2162 :); have q2164 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q13 q18) (HeckeWeil.Money.stepLT _ _ _ q23 q2163) :);
                                           (HeckeWeil.Money.crash _ q2164 :)
                                         exact byContradiction q2165)
  have hg (i j) (h : |r i - r j| ≤ 2*b) : i = j := by
    have : r i - r j = ((i.val : ℝ) - j.val) * (4*b) := by unfold r; ring
    rw [this] at h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with l|l|l
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 10000 10000 (Real.log 1))
       have q3 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q2
       let q4 := R * ε
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 126)
       let q6 : ℝ := Nat.cast i.val
       let q7 : ℝ := Nat.cast j.val
       let q8 := -q7
       let q9 := q6 + q8
       let q10 := q9 * q4
       let q11 := Real.log q10
       let q12 := HeckeWeil.Money.scale 10000 q11
       let q13 := HeckeWeil.Money.scale 10000 (Real.log q4) + q12
       let q14 := Real.log q9
       let q15 := HeckeWeil.Money.NormLemma.qp 0 249999 * q10
       let q16 := Real.log q15
       let q17 := HeckeWeil.Money.scale 10000 q16
       let q18 := HeckeWeil.Money.scale 10000 q14 + q17
       let q19 := q13 + q18
       let q20 := HeckeWeil.Money.NormLemma.qp 0 499999 * q4
       let q21 := Real.log q20
       let q22 := HeckeWeil.Money.scale 10000 q21
       let q23 := q22 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))
       let q24 := HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q23
       have q25 := HeckeWeil.Money.payLeft _ _ _ (q24 + (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))) _
         (HeckeWeil.Money.payLeft _ _ _ q19 _ q3)
       have q26 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))
       have q27 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0))) _ q26
       have q28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q27
       let q29 := HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20000 (Real.log 1)) + q19
       have q30 := HeckeWeil.Money.payRight _ _ _ q29 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q28)
       have q31 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q25 (HeckeWeil.Money.payNeg _ _ _ _ q30)
       have q32 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))
       have q33 := HeckeWeil.Money.payLeft 10000 q24 (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q23) (HeckeWeil.Money.scale 20000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) (HeckeWeil.Money.payLeft _ _ _ q23 _ q32)
       let q34 := HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10000 (Real.log 1)) + q19
       have q35 := HeckeWeil.Money.payLe _ _ _ _ _ _ q31 (HeckeWeil.Money.payRight _ _ _ q34 _ q33) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 249999))
       have q36 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))
       have q37 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ (HeckeWeil.Money.payRight _ _ _ q22 _ q36)
       have q38 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000
         (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) _ q37
       have q39 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0))
       have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q39
       have q41 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q40
       let q42 := HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + (q22 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999)))
       have q43 := HeckeWeil.Money.payRight _ _ _ q29 _ (HeckeWeil.Money.payRight _ _ _ q42 _ q41)
       have q44 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 q34 q29 _ _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q3)) (HeckeWeil.Money.payNeg _ _ _ _ q43)
       have q45 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q34 _ q38) q44 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 499999))
       have q46 := HeckeWeil.Money.payLeaf 69310000 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q47 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log 1)) _ q46
       have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q47
       let q49 := q42 + (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       have q50 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q48)
       let q51 := HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20000 (Real.log 1)) + q19
       have q52 := HeckeWeil.Money.payScale 10000 5 (q51 + q49) (q29 + q49) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q50
       have q53 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
       have q54 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q53
       have q55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0))) _ q54
       have q56 := HeckeWeil.Money.payRight _ _ _ q29 _ (HeckeWeil.Money.payRight _ _ _ q42 _ q55)
       have q57 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q52 q56) (@HeckeWeil.Money.payRight 10000 q49 _ q51 _ (@HeckeWeil.Money.payRight 10000 _ _ q42 _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ q40)))
         (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 499999 1 5 15624 rfl))
       have q58 := HeckeWeil.Money.stepLL _ _ _ q35 (HeckeWeil.Money.stepLL _ _ _ q45 q57)
       let q59 := q42 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       let q60 := q51 + q59
       have q61 := HeckeWeil.Money.payScale 10000 1 (q51 + (q42 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))))) q60 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) (@HeckeWeil.Money.payRight 10000 _ _ q51 _ (@HeckeWeil.Money.payRight 10000 _ _ q42 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ q54)))
       have q62 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
       have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q62
       have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0))) _ q63
       have q65 := HeckeWeil.Money.payRight _ _ _ q51 _ (HeckeWeil.Money.payRight _ _ _ q42 _ q64)
       have q66 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ q51 _ (@HeckeWeil.Money.payRight 10000 _ _ q42 _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ q27))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q61 q65)
         (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 249999 15624 1 15 rfl))
       have q67 := HeckeWeil.Money.payLeaf 69310000 40000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q68 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log 1)) _ q67
       have q69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q68
       have q70 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q69)
       have q71 := HeckeWeil.Money.payScale 10000 4 q60 (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20000 (Real.log 1)) + q19 + q59) (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) q70
       have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 20000 10000 (Real.log 1))
       have q73 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q72
       have q74 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q73)
       have q75 := HeckeWeil.Money.payLe _ _ _ _ _ _ q65 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q71 q74) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl))
       have q76 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))) _ (HeckeWeil.Money.payLeaf 0 10000 q21)
       have q77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ q76
       have q78 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000
         (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) _ q77
       let q79 := HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q19
       let q80 := HeckeWeil.Money.scale 0 q21
       have q81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ (HeckeWeil.Money.payRight _ _ _ q80 _ q36)
       have q82 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000
         (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) _ q81
       have q83 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log q4)
       have q84 := HeckeWeil.Money.payLeft 10000 q13 (HeckeWeil.Money.scale 20000 (Real.log q4) + q12) q18 (Real.log q4) (HeckeWeil.Money.payLeft _ _ _ q12 _ q83)
       have q85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _ q84
       let q86 := q80 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))
       let q87 := HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q86 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       have q88 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q79 _ q82) (HeckeWeil.Money.payLeft _ _ _ q87 _ q85)
       have q89 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 499999 q4) (HeckeWeil.Money.DB.mulPP _ _ hR he)
       have q90 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q89)
       have q91 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q79 _ q78) q88 q90
       have q92 := HeckeWeil.Money.stepLL _ _ _ q66 (HeckeWeil.Money.stepLL _ _ _ q75 q91)
       have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _
         (@HeckeWeil.Money.payRight 10000 _ q18 q13 q14 (@HeckeWeil.Money.payLeft 10000 _ _ q17 q14 (@HeckeWeil.Money.payLeaf 0 10000 q14)))
       have q94 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q93) (HeckeWeil.Money.payLeft _ _ _ q87 _ q85)
       have q95 := HeckeWeil.Money.payRight 10000 q12 (HeckeWeil.Money.scale 20000 q11) (HeckeWeil.Money.scale 10000 (Real.log q4)) q11 (HeckeWeil.Money.payLeaf 10000 10000 q11)
       let q96 := HeckeWeil.Money.scale 0 q14
       let q97 := q96 + q17
       have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _
         (HeckeWeil.Money.payLeft _ _ _ q97 _ q95)
       have q103 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ (HeckeWeil.Money.payLeaf 0 1 q7)
       let q104 := HeckeWeil.Money.scale 0 q8
       let q105 := HeckeWeil.Money.scale 1 q9
       let q106 := q104 + q105
       have q107 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q103)
       let q109 := HeckeWeil.Money.scale 0 q7
       have q110 := HeckeWeil.Money.payLeft _ _ _ q109 _ (HeckeWeil.Money.payLeaf 1 1 q6)
       let q111 := HeckeWeil.Money.scale 0 q9
       let q112 := q104 + q111
       have q113 := HeckeWeil.Money.payLeft _ _ _ q111 _ (HeckeWeil.Money.payLeaf 0 1 q8)
       let q114 := HeckeWeil.Money.scale 1 q8
       let q115 := HeckeWeil.Money.scale 2 q6 + q109
       have q116 := HeckeWeil.Money.payRight 1 q112 (q114 + q111) q115 q8 q113
       have q117 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q110) q116
       have q119 := HeckeWeil.Money.payRight _ _ _ q114 _ (HeckeWeil.Money.payLeaf 0 1 q9)
       have q120 := HeckeWeil.Money.payRight 1 (q114 + q111) (q114 + q105) q115 q9 q119
       have q125 := fun (q99 : q8 = q8) (q100 : q9 = q9) (q101 : q6 < q7) => have q108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q8 (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (@HeckeWeil.Money.payLeaf 0 1 q8))) q107
         (HeckeWeil.Money.weakenEq _ _ q99) :); have q118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q106 _ q9 (@HeckeWeil.Money.payRight 1 _ q105 q104 q9 (@HeckeWeil.Money.payLeaf 0 1 q9))) q117
         (HeckeWeil.Money.weakenEq _ _ q100) :); have q124 := (fun (q102 : 0 ≤ q9) => have q121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q115 + (q114 + q111))) q120 q102 :);
         have q122 := (HeckeWeil.Money.stepLT _ _ _ q121 (@HeckeWeil.Money.payLt 0 _ _ _ q6 q7 (@HeckeWeil.Money.payLeft 1 _ q115 _ q6 q110) (@HeckeWeil.Money.payLeft 1 _ _ _ q7 q103) q101) :); have q123 := (HeckeWeil.Money.stepLT _ _ _
         (HeckeWeil.Money.stepLL _ _ _ q108 q118) q122 :); (HeckeWeil.Money.crash _ q123 :) :); (HeckeWeil.Money.refuteLe _ _ q124 :)
       have q126 := HeckeWeil.Money.Translate.n_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.rr q7)
       have q127 := HeckeWeil.Money.protectCut _ q125 (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.Translate.yes _ _ q126 l)
       have q128 := HeckeWeil.Money.DB.mulMP _ _ q127 (HeckeWeil.Money.DB.mulPP _ _ hR he)
       have q129 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogM _ _ q128)
       have q130 := HeckeWeil.Money.payLe _ _ _ _ _ _ q94 (HeckeWeil.Money.payLeft _ _ _ q87 _ q98) q129
       have q131 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ q87 _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ q86 _ q32))) (HeckeWeil.Money.payLeft _ _ _ q87 _ q98)
       have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _
         (@HeckeWeil.Money.payRight 10000 q97 _ q13 q16 (@HeckeWeil.Money.payRight 10000 q17 _ q96 q16 (@HeckeWeil.Money.payLeaf 10000 10000 q16)))
       let q133 := HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q86 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       have q134 := HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.scaleSame 0 249999 q10) q128
       have q135 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogM _ _ q134)
       have q136 := HeckeWeil.Money.payLe _ _ _ _ _ _ q131 (HeckeWeil.Money.payLeft _ _ _ q133 _ q132) q135
       have q137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 48045692 1)
       let q138 := q13 + (q96 + HeckeWeil.Money.scale 20000 q16)
       have q139 := HeckeWeil.Money.payLeft _ _ _ q133 _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q137)
       let q140 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q138 + q133
       have q141 := HeckeWeil.Money.payScale 6932 6931 q140 (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q138 + q133) 1 q139
       have q142 := HeckeWeil.Money.payLeaf 69350000 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000 (Real.log 1)) _ q142
       have q144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q143
       have q145 := HeckeWeil.Money.payLeft _ _ _ q133 _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q144)
       let q146 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 138670000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q138 + q133
       have q147 := HeckeWeil.Money.payScale 6932 10000 q140 q146 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q145
       have q148 := HeckeWeil.Money.payLt _ _ _ _ _ _ q141 q147 HeckeWeil.Money.LogConst.lower
       have q149 := HeckeWeil.Money.stepLT _ _ _ q130 (HeckeWeil.Money.stepLT _ _ _ q136 q148)
       have q150 := HeckeWeil.Money.payLeaf 69360000 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000 (Real.log 1)) _ q150
       have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q151
       have q153 := HeckeWeil.Money.payLeft _ _ _ q133 _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q152)
       let q154 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q138 + q133
       have q155 := HeckeWeil.Money.payScale 6931 10000 q154 q146 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q153
       have q156 := HeckeWeil.Money.payScale 6931 6932 q154 (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q138 + q133) 1
         (@HeckeWeil.Money.payLeft 48045692 _ _ q133 _ (@HeckeWeil.Money.payLeft 48045692 _ _ q138 _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1))))
       have q157 := HeckeWeil.Money.payLt _ _ _ _ _ _ q155 q156 HeckeWeil.Money.LogConst.upper
       have q158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _
         (@HeckeWeil.Money.payRight 10000 q97 _ q13 q16 (@HeckeWeil.Money.payRight 10000 q17 _ q96 q16 (@HeckeWeil.Money.payLeaf 10000 10000 q16)))
       have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))) _ (HeckeWeil.Money.payLeaf 0 10000 q21)
       have q160 := HeckeWeil.Money.payRight 10000 q86 q23 (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) q21 q159
       have q161 := HeckeWeil.Money.payLeft 10000 (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q86) q24 (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) q21 q160
       let q162 := q13 + q97
       have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q162) _ q161
       let q165 := -q15
       let q166 := |q15|
       have q169 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q166 + HeckeWeil.Money.scale 1 q20) _ (HeckeWeil.Money.payLeaf 1 1 q15)
       have q170 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q20) _ (HeckeWeil.Money.payLeaf 1 1 q166)
       have q171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q15) _ q170
       have q177 := fun (q164 : q165 ≤ q166) (q167 : q166 ≤ q20) => have q172 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q169) q171 q164 :); have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q171
         (@HeckeWeil.Money.payRight 1 _ _ _ q20 (@HeckeWeil.Money.payRight 1 _ _ _ q20 (@HeckeWeil.Money.payLeaf 1 1 q20))) q167 :); have q176 := (fun (q168 : q20 < q165) => have q174 := (HeckeWeil.Money.payLt _ _ _ _ _ _
         (@HeckeWeil.Money.payRight 1 _ _ _ q20 (@HeckeWeil.Money.payRight 1 _ _ _ q20 (@HeckeWeil.Money.payLeaf 1 1 q20))) (HeckeWeil.Money.payNeg _ _ _ _ q169) q168 :); have q175 := (HeckeWeil.Money.stepLT _ _ _ q172
         (HeckeWeil.Money.stepLT _ _ _ q173 q174) :); (HeckeWeil.Money.crash _ q175 :) :); (HeckeWeil.Money.refuteLt _ _ q176 :)
       have q178 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q179 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
       have q180 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
       have q181 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
       have q182 := HeckeWeil.Money.NormLemma.tr _ _ _ q179 (HeckeWeil.Money.NormLemma.tr _ _ _ q180 q181)
       have q183 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q182
       have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q183) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
       have q185 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm ε R) q184
       have q186 := HeckeWeil.Money.NormLemma.ticomm q4 (HeckeWeil.Money.NormLemma.qp 0 999999)
       have q187 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv (ε * R) (10 ^ 6)) (HeckeWeil.Money.NormLemma.tr _ _ _ q185 q186)
       have q188 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q187
       have q189 := HeckeWeil.Money.NormLemma.tr _ _ _ q188 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q4) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q4 q4
         (@HeckeWeil.Money.NormLemma.qp_mul 3 0 0 999999 0 249999 rfl) (@HeckeWeil.Money.NormLemma.rr q4)))
       have q190 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.Translate.rsub q6 q7) q189
       have q191 := HeckeWeil.Money.NormLemma.ticomm q9 (HeckeWeil.Money.NormLemma.qp 0 249999 * q4)
       have q192 := HeckeWeil.Money.NormLemma.tr _ _ _ q191 (@HeckeWeil.Money.NormLemma.tr _ _ q15 (@HeckeWeil.Money.NormLemma.tiass _ q4 q9) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q10 (@HeckeWeil.Money.NormLemma.rr _)
         (@HeckeWeil.Money.NormLemma.ticomm q4 q9)))
       have q193 := HeckeWeil.Money.NormLemma.co abs _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q190 q192)
       have q194 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) q187) (@HeckeWeil.Money.NormLemma.tr _ _ q20 (@HeckeWeil.Money.NormLemma.tiass' _ _ q4)
         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q4 q4 (@HeckeWeil.Money.NormLemma.qp_mul 1 0 0 999999 0 499999 rfl) (@HeckeWeil.Money.NormLemma.rr q4)))
       have q195 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       have q196 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q197 := HeckeWeil.Money.Translate.r_le (|(q6 - q7) * (4 * buffer ε R)|) (2 * buffer ε R) _ _ q193 q194
       have q198 := HeckeWeil.Money.protectCut _ q177 (HeckeWeil.Money.DB.absB q15) (HeckeWeil.Money.Translate.yes _ _ q197 h)
       have q199 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.left q15) _ _ _ (HeckeWeil.Money.Bridge.right q20) q134 q198
       have q200 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q158) q163 q199
       have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 20000 10000 (Real.log 1))
       have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q201
       let q203 := q24 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       have q204 := HeckeWeil.Money.payLeft _ _ _ q203 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q202)
       have q205 := HeckeWeil.Money.payRight _ _ _ q13 _ (@HeckeWeil.Money.payLeft 10000 q96 _ q17 q14 (@HeckeWeil.Money.payLeaf 0 10000 q14))
       have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20000 (Real.log 1))) _ q205
       have q211 := HeckeWeil.Money.payLeft _ _ _ q105 _ (HeckeWeil.Money.payLeaf 0 1 q8)
       have q212 := HeckeWeil.Money.payRight 1 q106 (q114 + q105) (HeckeWeil.Money.scale 1 q7) q8 q211
       let q213 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 q6
       have q214 := HeckeWeil.Money.payLeft _ _ _ q106 _ (HeckeWeil.Money.payLeaf 0 1 q7)
       have q215 := HeckeWeil.Money.payRight 1 (q109 + q106) (HeckeWeil.Money.scale 1 q7 + q106) q213 q7 q214
       have q217 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeaf 0 1 q9)
       have q218 := HeckeWeil.Money.payRight 1 q112 q106 q109 q9 q217
       have q219 := HeckeWeil.Money.payRight 1 (q109 + q112) (q109 + q106) q213 q9 q218
       have q220 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ (HeckeWeil.Money.payLeaf 1 1 q6)
       have q221 := HeckeWeil.Money.payLeft _ _ _ (q109 + q112) _ q220
       let q222 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 2 q6
       have q223 := HeckeWeil.Money.payRight _ _ _ q222 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q113)
       have q225 := HeckeWeil.Money.payRight _ _ _ q222 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q119)
       have q226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q6) _ (HeckeWeil.Money.payLeaf 1 1 1)
       have q227 := HeckeWeil.Money.payLeft _ _ _ (q109 + (q114 + q105)) _ q226
       have q232 := fun (q207 : q8 = q8) (q208 : q9 = q9) (q209 : q6 + 1 ≤ q7) => have q216 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q213 _ q212) (HeckeWeil.Money.payNeg _ _ _ _ q215)
         (HeckeWeil.Money.weakenEq _ _ q207) :); have q224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q219 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q221 q223) (HeckeWeil.Money.weakenEq _ _ q208) :); have q231 := (fun (q210 : -q9 < 1) =>
         have q228 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q225) q227 q210 :); have q229 := (HeckeWeil.Money.stepTL _ _ _ q228 (@HeckeWeil.Money.payLe 1 _ _ _ _ q7 (@HeckeWeil.Money.payPlus 1 _ _ _ q6 _
         (@HeckeWeil.Money.payLeft 1 q213 q222 _ q6 q220) q227) (@HeckeWeil.Money.payRight 1 _ _ q213 q7 (@HeckeWeil.Money.payLeft 1 q109 _ _ q7 (HeckeWeil.Money.payLeaf 0 1 q7))) q209) :); have q230 := (HeckeWeil.Money.stepLT _ _ _
         (HeckeWeil.Money.stepLL _ _ _ q216 q224) q229 :); (HeckeWeil.Money.crash _ q230 :) :); (HeckeWeil.Money.refuteLt _ _ q231 :)
       have q233 := HeckeWeil.Money.Translate.n_gap _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.Translate.yes _ _ q126 l)
       have q234 := HeckeWeil.Money.protectCut _ q232 (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.rr q9) q233
       have q235 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.left q9) HeckeWeil.Money.DB.onePos q234
       have q236 := HeckeWeil.Money.payLe _ _ _ _ _ _ q204 (HeckeWeil.Money.payLeft _ _ _ q203 _ q206) q235
       have q237 := HeckeWeil.Money.stepTL _ _ _ q157 (HeckeWeil.Money.stepLL _ _ _ q200 q236)
       have q238 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q58 q92) (HeckeWeil.Money.stepTT _ _ _ q149 q237)
       have q239 := fun (q1 : ¬i.val = j.val) => HeckeWeil.Money.crash _ q238
       exact byContradiction q239)
    · exact l
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 10000 10000 (Real.log 1))
       have q3 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q2
       let q4 := R * ε
       let q5 := Real.log q4
       have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 126)
       let q7 : ℝ := Nat.cast i.val
       let q8 : ℝ := Nat.cast j.val
       let q9 := -q8
       let q10 := q7 + q9
       let q11 := q10 * q4
       let q12 := Real.log q11
       let q13 := HeckeWeil.Money.scale 10000 q12
       let q14 := HeckeWeil.Money.scale 10000 q5 + q13
       let q15 := Real.log q10
       let q16 := HeckeWeil.Money.NormLemma.qp 0 249999 * q11
       let q17 := Real.log q16
       let q18 := HeckeWeil.Money.scale 10000 q17
       let q19 := HeckeWeil.Money.scale 10000 q15 + q18
       let q20 := q14 + q19
       let q21 := HeckeWeil.Money.NormLemma.qp 0 499999 * q4
       let q22 := Real.log q21
       let q23 := HeckeWeil.Money.scale 10000 q22
       let q24 := q23 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))
       let q25 := HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q24
       have q26 := HeckeWeil.Money.payLeft _ _ _ (q25 + (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))) _
         (HeckeWeil.Money.payLeft _ _ _ q20 _ q3)
       have q27 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))
       have q28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0))) _ q27
       have q29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q28
       let q30 := HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20000 (Real.log 1)) + q20
       have q31 := HeckeWeil.Money.payRight _ _ _ q30 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q29)
       have q32 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q26 (HeckeWeil.Money.payNeg _ _ _ _ q31)
       have q33 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))
       have q34 := HeckeWeil.Money.payLeft 10000 q25 (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q24) (HeckeWeil.Money.scale 20000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) (HeckeWeil.Money.payLeft _ _ _ q24 _ q33)
       let q35 := HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 10000 (Real.log 1)) + q20
       have q36 := HeckeWeil.Money.payLe _ _ _ _ _ _ q32 (HeckeWeil.Money.payRight _ _ _ q35 _ q34) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 249999))
       have q37 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))
       have q38 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ (HeckeWeil.Money.payRight _ _ _ q23 _ q37)
       have q39 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000
         (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) _ q38
       have q40 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0))
       have q41 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0))) _ q40
       have q42 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q41
       let q43 := HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + (q23 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999)))
       have q44 := HeckeWeil.Money.payRight _ _ _ q30 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q42)
       have q45 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 q35 q30 _ _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q3)) (HeckeWeil.Money.payNeg _ _ _ _ q44)
       have q46 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q35 _ q39) q45 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 499999))
       have q47 := HeckeWeil.Money.payLeaf 69310000 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q48 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log 1)) _ q47
       have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q48
       let q50 := q43 + (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 0 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       have q51 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q49)
       let q52 := HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20000 (Real.log 1)) + q20
       have q53 := HeckeWeil.Money.payScale 10000 5 (q52 + q50) (q30 + q50) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q51
       have q54 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
       have q55 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q54
       have q56 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0))) _ q55
       have q57 := HeckeWeil.Money.payRight _ _ _ q30 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q56)
       have q58 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q53 q57) (@HeckeWeil.Money.payRight 10000 q50 _ q52 _ (@HeckeWeil.Money.payRight 10000 _ _ q43 _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ q41)))
         (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 499999 1 5 15624 rfl))
       have q59 := HeckeWeil.Money.stepLL _ _ _ q36 (HeckeWeil.Money.stepLL _ _ _ q46 q58)
       let q60 := q43 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       let q61 := q52 + q60
       have q62 := HeckeWeil.Money.payScale 10000 1 (q52 + (q43 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))))) q61 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) (@HeckeWeil.Money.payRight 10000 _ _ q52 _ (@HeckeWeil.Money.payRight 10000 _ _ q43 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ q55)))
       have q63 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
       have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q63
       have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0))) _ q64
       have q66 := HeckeWeil.Money.payRight _ _ _ q52 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q65)
       have q67 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ q52 _ (@HeckeWeil.Money.payRight 10000 _ _ q43 _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ q28))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q62 q66)
         (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 249999 15624 1 15 rfl))
       have q68 := HeckeWeil.Money.payLeaf 69310000 40000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q69 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log 1)) _ q68
       have q70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q69
       have q71 := HeckeWeil.Money.payLeft _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q70)
       have q72 := HeckeWeil.Money.payScale 10000 4 q61 (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20000 (Real.log 1)) + q20 + q60) (Real.log
         (HeckeWeil.Money.NormLemma.qp 1 0)) q71
       have q73 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 20000 10000 (Real.log 1))
       have q74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q73
       have q75 := HeckeWeil.Money.payLeft _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q74)
       have q76 := HeckeWeil.Money.payLe _ _ _ _ _ _ q66 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q72 q75) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl))
       have q77 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))) _ (HeckeWeil.Money.payLeaf 0 10000 q22)
       have q78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ q77
       have q79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000
         (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) _ q78
       let q80 := HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q20
       let q81 := HeckeWeil.Money.scale 0 q22
       have q82 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) _ (HeckeWeil.Money.payRight _ _ _ q81 _ q37)
       have q83 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000
         (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) _ q82
       have q84 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payLeaf 10000 10000 q5)
       have q85 := HeckeWeil.Money.payLeft 10000 q14 (HeckeWeil.Money.scale 20000 q5 + q13) q19 q5 q84
       have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _ q85
       let q87 := q81 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))
       let q88 := HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q87 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       have q89 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q80 _ q83) (HeckeWeil.Money.payLeft _ _ _ q88 _ q86)
       have q90 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 499999 q4) (HeckeWeil.Money.DB.mulPP _ _ hR he)
       have q91 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q90)
       have q92 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q80 _ q79) q89 q91
       have q93 := HeckeWeil.Money.stepLL _ _ _ q67 (HeckeWeil.Money.stepLL _ _ _ q76 q92)
       have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _
         (@HeckeWeil.Money.payRight 10000 _ q19 q14 q15 (@HeckeWeil.Money.payLeft 10000 _ _ q18 q15 (@HeckeWeil.Money.payLeaf 0 10000 q15)))
       have q95 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q88 _ q94) (HeckeWeil.Money.payLeft _ _ _ q88 _ q86)
       have q96 := HeckeWeil.Money.payRight 10000 q13 (HeckeWeil.Money.scale 20000 q12) (HeckeWeil.Money.scale 10000 q5) q12 (HeckeWeil.Money.payLeaf 10000 10000 q12)
       let q97 := HeckeWeil.Money.scale 0 q15
       let q98 := q97 + q18
       have q99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _
         (HeckeWeil.Money.payLeft _ _ _ q98 _ q96)
       have q104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ (HeckeWeil.Money.payLeaf 1 1 q8)
       let q105 := HeckeWeil.Money.scale 1 q10
       let q106 := HeckeWeil.Money.scale 1 q9 + q105
       have q107 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q104)
       let q109 := HeckeWeil.Money.scale 2 q8
       have q110 := HeckeWeil.Money.payLeft _ _ _ q109 _ (HeckeWeil.Money.payLeaf 0 1 q7)
       have q111 := HeckeWeil.Money.payLeft _ _ _ q105 _ (HeckeWeil.Money.payLeaf 1 1 q9)
       have q112 := HeckeWeil.Money.payRight 1 q106 (HeckeWeil.Money.scale 2 q9 + q105) (HeckeWeil.Money.scale 1 q7 + q109) q9 q111
       have q113 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q110) q112
       have q115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ (HeckeWeil.Money.payLeaf 1 1 q10)
       let q116 := HeckeWeil.Money.scale 0 q7 + q109
       have q121 := fun (q100 : q9 = q9) (q101 : q10 = q10) (q102 : q8 < q7) => have q108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q107 (@HeckeWeil.Money.payRight 1 q106 _ _ q9 (@HeckeWeil.Money.payLeft 1 _ _ q105 q9
         (@HeckeWeil.Money.payLeaf 1 1 q9))) (HeckeWeil.Money.flipEq _ _ q100) :); have q114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q113 (@HeckeWeil.Money.payRight 1 q106 _ _ q10 (@HeckeWeil.Money.payRight 1 q105 _ _ q10
         (@HeckeWeil.Money.payLeaf 1 1 q10))) (HeckeWeil.Money.flipEq _ _ q101) :); have q120 := (fun (q103 : q10 ≤ 0) => have q117 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q116 _ q115)
         (HeckeWeil.Money.payZero 1 (q116 + q106)) q103 :); have q118 := (HeckeWeil.Money.stepLT _ _ _ q117 (@HeckeWeil.Money.payLt 0 _ _ _ q8 q7 (@HeckeWeil.Money.payLeft 1 _ q116 q106 q8 (@HeckeWeil.Money.payRight 1 _ q109 _ q8
         (HeckeWeil.Money.payLeaf 1 1 q8))) (@HeckeWeil.Money.payLeft 1 _ _ q106 q7 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (HeckeWeil.Money.payLeaf 0 1 q7))) q102) :); have q119 := (HeckeWeil.Money.stepLT _ _ _
         (HeckeWeil.Money.stepLL _ _ _ q108 q114) q118 :); (HeckeWeil.Money.crash _ q119 :) :); (HeckeWeil.Money.refuteLe _ _ q120 :)
       have q122 := HeckeWeil.Money.Translate.n_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.rr q7)
       have q123 := HeckeWeil.Money.protectCut _ q121 (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.rr q10) (HeckeWeil.Money.Translate.yes _ _ q122 l)
       have q124 := HeckeWeil.Money.DB.mulPP _ _ q123 (HeckeWeil.Money.DB.mulPP _ _ hR he)
       have q125 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q124)
       have q126 := HeckeWeil.Money.payLe _ _ _ _ _ _ q95 (HeckeWeil.Money.payLeft _ _ _ q88 _ q99) q125
       have q127 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ q88 _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ q87 _ q33))) (HeckeWeil.Money.payLeft _ _ _ q88 _ q99)
       have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _
         (@HeckeWeil.Money.payRight 10000 q98 _ q14 q17 (@HeckeWeil.Money.payRight 10000 q18 _ q97 q17 (@HeckeWeil.Money.payLeaf 10000 10000 q17)))
       let q129 := HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999)) + q87
       let q130 := q129 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       have q131 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 249999 q11) q124
       have q132 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q131)
       have q133 := HeckeWeil.Money.payLe _ _ _ _ _ _ q127 (HeckeWeil.Money.payLeft _ _ _ q130 _ q128) q132
       have q134 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 48045692 1)
       let q135 := q14 + (q97 + HeckeWeil.Money.scale 20000 q17)
       have q136 := HeckeWeil.Money.payLeft _ _ _ q130 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q134)
       let q137 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q135 + q130
       have q138 := HeckeWeil.Money.payScale 6932 6931 q137 (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69350000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q135 + q130) 1 q136
       have q139 := HeckeWeil.Money.payLeaf 69350000 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000 (Real.log 1)) _ q139
       have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q140
       have q142 := HeckeWeil.Money.payLeft _ _ _ q130 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q141)
       let q143 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 138670000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q135 + q130
       have q144 := HeckeWeil.Money.payScale 6932 10000 q137 q143 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q142
       have q145 := HeckeWeil.Money.payLt _ _ _ _ _ _ q138 q144 HeckeWeil.Money.LogConst.lower
       have q146 := HeckeWeil.Money.stepLT _ _ _ q126 (HeckeWeil.Money.stepLT _ _ _ q133 q145)
       have q147 := HeckeWeil.Money.payLeaf 69360000 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       have q148 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30000 (Real.log 1)) _ q147
       have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q148
       have q150 := HeckeWeil.Money.payLeft _ _ _ q130 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q149)
       let q151 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q135 + q130
       have q152 := HeckeWeil.Money.payScale 6931 10000 q151 q143 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q150
       have q153 := HeckeWeil.Money.payScale 6931 6932 q151 (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q135 + q130) 1
         (@HeckeWeil.Money.payLeft 48045692 _ _ q130 _ (@HeckeWeil.Money.payLeft 48045692 _ _ q135 _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1))))
       have q154 := HeckeWeil.Money.payLt _ _ _ _ _ _ q152 q153 HeckeWeil.Money.LogConst.upper
       have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1))) _
         (@HeckeWeil.Money.payRight 10000 q98 _ q14 q17 (@HeckeWeil.Money.payRight 10000 q18 _ q97 q17 (@HeckeWeil.Money.payLeaf 10000 10000 q17)))
       have q156 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 499999))) _ (HeckeWeil.Money.payLeaf 0 10000 q22)
       have q157 := HeckeWeil.Money.payRight 10000 q87 q24 (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 249999))) q22 q156
       have q158 := HeckeWeil.Money.payLeft 10000 q129 q25 (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)))) q22 q157
       let q159 := q14 + q98
       have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 30000 (Real.log 1)) + q159) _ q158
       let q162 := |q16|
       have q165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q162 + HeckeWeil.Money.scale 1 q21) _ (HeckeWeil.Money.payLeaf 0 1 q16)
       have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q21) _ (HeckeWeil.Money.payLeaf 1 1 q162)
       have q167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q16) _ q166
       have q172 := fun (q161 : q16 ≤ q162) (q163 : q162 ≤ q21) => have q168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q167 (@HeckeWeil.Money.payRight 1 _ _ _ q21 (@HeckeWeil.Money.payRight 1 _ _ _ q21
         (@HeckeWeil.Money.payLeaf 1 1 q21))) q163 :); have q171 := (fun (q164 : q21 < q16) => have q169 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q21 (@HeckeWeil.Money.payRight 1 _ _ _ q21
         (@HeckeWeil.Money.payLeaf 1 1 q21))) q165 q164 :); have q170 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q165 q167 q161) (HeckeWeil.Money.stepLT _ _ _ q168 q169) :); (HeckeWeil.Money.crash _ q170 :) :);
         (HeckeWeil.Money.refuteLt _ _ q171 :)
       have q173 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q174 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
       have q175 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
       have q176 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
       have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ q174 (HeckeWeil.Money.NormLemma.tr _ _ _ q175 q176)
       have q178 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q177
       have q179 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q178) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
       have q180 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm ε R) q179
       have q181 := HeckeWeil.Money.NormLemma.ticomm q4 (HeckeWeil.Money.NormLemma.qp 0 999999)
       have q182 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv (ε * R) (10 ^ 6)) (HeckeWeil.Money.NormLemma.tr _ _ _ q180 q181)
       have q183 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q182
       have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ q183 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q4) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q4 q4
         (@HeckeWeil.Money.NormLemma.qp_mul 3 0 0 999999 0 249999 rfl) (@HeckeWeil.Money.NormLemma.rr q4)))
       have q185 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.Translate.rsub q7 q8) q184
       have q186 := HeckeWeil.Money.NormLemma.ticomm q10 (HeckeWeil.Money.NormLemma.qp 0 249999 * q4)
       have q187 := HeckeWeil.Money.NormLemma.tr _ _ _ q186 (@HeckeWeil.Money.NormLemma.tr _ _ q16 (@HeckeWeil.Money.NormLemma.tiass _ q4 q10) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q11 (@HeckeWeil.Money.NormLemma.rr _)
         (@HeckeWeil.Money.NormLemma.ticomm q4 q10)))
       have q188 := HeckeWeil.Money.NormLemma.co abs _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q185 q187)
       have q189 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) q182) (@HeckeWeil.Money.NormLemma.tr _ _ q21 (@HeckeWeil.Money.NormLemma.tiass' _ _ q4)
         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q4 q4 (@HeckeWeil.Money.NormLemma.qp_mul 1 0 0 999999 0 499999 rfl) (@HeckeWeil.Money.NormLemma.rr q4)))
       have q190 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       have q191 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q192 := HeckeWeil.Money.Translate.r_le (|(q7 - q8) * (4 * buffer ε R)|) (2 * buffer ε R) _ _ q188 q189
       have q193 := HeckeWeil.Money.protectCut _ q172 (HeckeWeil.Money.DB.absA q16) (HeckeWeil.Money.Translate.yes _ _ q192 h)
       have q194 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q16) _ _ _ (HeckeWeil.Money.Bridge.right q21) q131 q193
       have q195 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q155) q160 q194
       have q196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 20000 10000 (Real.log 1))
       have q197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q196
       let q198 := q25 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 249999 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 499999 0)) + (HeckeWeil.Money.scale 10000 (Real.log
         (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))))
       have q199 := HeckeWeil.Money.payLeft _ _ _ q198 _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q197)
       have q200 := HeckeWeil.Money.payRight _ _ _ q14 _ (@HeckeWeil.Money.payLeft 10000 q97 _ q18 q15 (@HeckeWeil.Money.payLeaf 0 10000 q15))
       have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 69360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 20000 (Real.log 1))) _ q200
       have q206 := HeckeWeil.Money.payLeft _ _ _ q106 _ (HeckeWeil.Money.payLeaf 1 1 q8)
       let q207 := q109 + q106
       let q208 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 q7
       have q209 := HeckeWeil.Money.payRight 1 (HeckeWeil.Money.scale 1 q8 + q106) q207 q208 q8 q206
       have q210 := HeckeWeil.Money.payRight _ _ _ q208 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q111)
       have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 0 q7) _ (HeckeWeil.Money.payRight _ _ _ q109 _ q115)
       have q214 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q7) _ (HeckeWeil.Money.payLeaf 1 1 1)
       have q219 := fun (q202 : q9 = q9) (q203 : q10 = q10) (q204 : q8 + 1 ≤ q7) => have q211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q209) q210 (HeckeWeil.Money.flipEq _ _ q202) :);
         have q212 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 1 _ _ _ q7 q9 (@HeckeWeil.Money.payLeft 1 _ q208 q207 q7 (@HeckeWeil.Money.payRight 1 _ _ _ q7 (HeckeWeil.Money.payLeaf 0 1 q7))) q210)
         (@HeckeWeil.Money.payRight 1 q207 _ _ q10 (@HeckeWeil.Money.payRight 1 q106 _ q109 q10 q115)) (HeckeWeil.Money.flipEq _ _ q203) :); have q218 := (fun (q205 : q10 < 1) => have q215 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q213
         (HeckeWeil.Money.payLeft _ _ _ q207 _ q214) q205 :); have q216 := (HeckeWeil.Money.stepTL _ _ _ q215 (@HeckeWeil.Money.payLe 1 _ _ _ _ q7 (@HeckeWeil.Money.payPlus 1 _ _ _ q8 _ (@HeckeWeil.Money.payRight 1 _ q207 _ q8 q206)
         (HeckeWeil.Money.payLeft _ _ _ q207 _ q214)) (@HeckeWeil.Money.payLeft 1 _ q208 _ q7 (@HeckeWeil.Money.payRight 1 _ _ _ q7 (HeckeWeil.Money.payLeaf 0 1 q7))) q204) :); have q217 := (HeckeWeil.Money.stepLT _ _ _
         (HeckeWeil.Money.stepLL _ _ _ q211 q212) q216 :); (HeckeWeil.Money.crash _ q217 :) :); (HeckeWeil.Money.refuteLt _ _ q218 :)
       have q220 := HeckeWeil.Money.Translate.n_gap _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.Translate.yes _ _ q122 l)
       have q221 := HeckeWeil.Money.protectCut _ q219 (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.rr q10) q220
       have q222 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right q10) HeckeWeil.Money.DB.onePos q221
       have q223 := HeckeWeil.Money.payLe _ _ _ _ _ _ q199 (HeckeWeil.Money.payLeft _ _ _ q198 _ q201) q222
       have q224 := HeckeWeil.Money.stepTL _ _ _ q154 (HeckeWeil.Money.stepLL _ _ _ q195 q223)
       have q225 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q59 q93) (HeckeWeil.Money.stepTT _ _ _ q146 q224)
       have q226 := fun (q1 : ¬i.val = j.val) => HeckeWeil.Money.crash _ q225
       exact byContradiction q226)
  let o i j := flagged n (p i).val (r j) b
  obtain ⟨j,hj⟩ := by_rows o (fun i => few (p i).val _ _ (n := n) hr hg)
  let code (t : Grid d) (a : Grid (8*n)) := dist t.val a.val ≤ r j
  let label t := Function.invFun code (code t)
  refine ⟨label,({i | o i j} : Finset ι), ?_, by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 _
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 : ℝ := Nat.cast (Fintype.card ι)
                                                  let q5 := HeckeWeil.Money.NormLemma.qp 63 0 * q3
                                                  have q9 := fun (q4 : 0 < q5) => have q8 := (fun (q6 : q3 ≤ 0) => have q7 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 63 0 q3) q6 :);
                                                    (HeckeWeil.Money.absurdLe _ _ q7 q4 :) :); (HeckeWeil.Money.refuteLe _ _ q8 :)
                                                  let q11 := HeckeWeil.Money.NormLemma.qp 127 0 * ε⁻¹
                                                  let q12 := HeckeWeil.Money.scale 1 q11
                                                  let q14 := -q11
                                                  let q16 : ℝ := Int.cast ⌊q14⌋
                                                  let q17 := -q16
                                                  let q20 := max q17 0
                                                  let q23 := HeckeWeil.Money.scale 0 ε⁻¹
                                                  let q24 := HeckeWeil.Money.scale 1 q14
                                                  let q25 := q12 + q24
                                                  let q26 := q23 + q25
                                                  let q27 := HeckeWeil.Money.scale 1 q16
                                                  let q28 := HeckeWeil.Money.scale 1 q17
                                                  let q29 := HeckeWeil.Money.scale 1 q20
                                                  let q30 := q28 + q29
                                                  let q31 := q27 + q30
                                                  let q32 := q26 + q31
                                                  let q33 := HeckeWeil.Money.scale 128 ε⁻¹ + q25
                                                  have q34 := HeckeWeil.Money.payScale 1 128 q32 (q33 + q31) (ε⁻¹) (@HeckeWeil.Money.payLeft 128 _ _ _ _ (@HeckeWeil.Money.payLeft 128 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 128 _)))
                                                  have q35 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeaf 1 1 q11)
                                                  have q36 := HeckeWeil.Money.payLeft _ _ _ q31 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q35)
                                                  have q37 := HeckeWeil.Money.payScale 1 1 q32 (q23 + (HeckeWeil.Money.scale 2 q11 + q24) + q31) q11 q36
                                                  have q39 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q11) _ (HeckeWeil.Money.payLeaf 0 1 q14)
                                                  have q40 := HeckeWeil.Money.payLeft _ _ _ q31 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q39)
                                                  let q41 := HeckeWeil.Money.scale 0 q14
                                                  have q42 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payLeaf 1 1 q11)
                                                  have q43 := HeckeWeil.Money.payLeft _ _ _ q31 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q42)
                                                  have q45 := HeckeWeil.Money.payLeft _ _ _ q30 _ (HeckeWeil.Money.payLeaf 1 1 q16)
                                                  let q46 := q23 + (q12 + q41)
                                                  have q47 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q46 _ q45)
                                                  have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q16) _ (@HeckeWeil.Money.payLeft 1 q28 _ q29 q17 (@HeckeWeil.Money.payLeaf 1 1 q17))
                                                  let q51 := HeckeWeil.Money.scale 2 q17 + q29
                                                  have q52 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payLeaf 1 1 q16)
                                                  have q53 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payLeaf 0 1 q14)
                                                  have q54 := HeckeWeil.Money.payLeft _ _ _ (q27 + q51) _ (HeckeWeil.Money.payRight _ _ _ q23 _ q53)
                                                  have q56 := HeckeWeil.Money.payRight _ _ _ q27 _ (@HeckeWeil.Money.payLeft 1 q28 _ q29 q17 (@HeckeWeil.Money.payLeaf 1 1 q17))
                                                  have q57 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payLeaf 1 1 q20)
                                                  have q58 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q57)
                                                  let q60 := q27 + (q28 + HeckeWeil.Money.scale 2 q20)
                                                  have q61 := HeckeWeil.Money.payLeft _ _ _ q25 _ (HeckeWeil.Money.payLeaf 0 128 (ε⁻¹))
                                                  have q67 := fun (q10 : q12 = HeckeWeil.Money.scale 128 ε⁻¹) (q13 : q14 = q14) (q15 : q17 = q17) (q18 : q16 ≤ q14) (q19 : q17 ≤ q20) (q21 : 0 < ε⁻¹) =>
                                                    have q38 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q37 (HeckeWeil.Money.flipEq _ _ q10) :); have q44 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q40 (HeckeWeil.Money.payNeg _ _ _ _ q43)
                                                    (HeckeWeil.Money.weakenEq _ _ q13) :); have q49 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q47 (HeckeWeil.Money.payRight _ _ _ q46 _ q48) (HeckeWeil.Money.flipEq _ _ q15) :);
                                                    have q50 := (HeckeWeil.Money.stepLL _ _ _ q38 (HeckeWeil.Money.stepLL _ _ _ q44 q49) :); have q55 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (HeckeWeil.Money.payRight _ _ _ q46 _ q52) q54 q18 :); have q59 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q26 _ q56) q58 q19 :);
                                                    have q62 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 128 (q26 + q60)) (HeckeWeil.Money.payLeft _ _ _ q60 _ q61) q21 :); have q66 := (fun (q22 : q20 ≤ 0) =>
                                                    have q63 := (HeckeWeil.Money.stepTL _ _ _ q62 (@HeckeWeil.Money.payLe 1 _ _ _ q20 _ (@HeckeWeil.Money.payRight 1 q31 q60 q33 q20 (HeckeWeil.Money.payRight _ _ _ q27 _ q57))
                                                    (@HeckeWeil.Money.payZero 1 _) q22) :); have q64 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q55 q59) q63 :); (HeckeWeil.Money.crash _
                                                    (HeckeWeil.Money.stepLT _ _ _ q50 q64) :) :); (HeckeWeil.Money.refuteLe _ _ q66 :)
                                                  have q68 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame ε) he
                                                  have q69 := HeckeWeil.Money.protectCut _ q67 (HeckeWeil.Money.DB.mulScale 127 0 (ε⁻¹)) (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.DB.floorA q14)
                                                    (HeckeWeil.Money.DB.maxA q17 0) q68
                                                  let q70 := q3 * ε
                                                  have q71 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
                                                  have q72 := HeckeWeil.Money.DB.mulNN _ _ q71 (HeckeWeil.Money.relax _ _ he)
                                                  have q73 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 1 q70) q72
                                                  have q74 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                  have q75 := HeckeWeil.Money.NormLemma.tr _ _ _ q74 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                                  have q76 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr ε) q75
                                                  have q77 := HeckeWeil.Money.NormLemma.ticomm ε (HeckeWeil.Money.NormLemma.qp 0 1)
                                                  have q78 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv ε 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q76 q77)
                                                  have q79 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q78 (HeckeWeil.Money.NormLemma.rr q3)
                                                  have q80 := HeckeWeil.Money.NormLemma.tr _ _ _ q79 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ ε q3) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q70
                                                    (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm ε q3)))
                                                  have q81 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                                  have q82 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 126)
                                                  have q83 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                  let q84 : ℝ := Nat.cast #{i | flagged ⌈1 / R⌉₊ (p i).val (1 / (16 * Nat.cast ⌈1 / R⌉₊) + Nat.cast j.val * (4 * buffer ε R)) (buffer ε R)}
                                                  have q85 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q84) q80
                                                  have q88 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 127) (HeckeWeil.Money.NormLemma.rr (ε⁻¹))
                                                  have q89 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 128 ε) q88
                                                  have q90 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q89)
                                                  have q91 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil (128 / ε)) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q90)
                                                  have q92 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q91 (HeckeWeil.Money.NormLemma.rr 0)
                                                  have q93 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil (128 / ε)) q92
                                                  have q94 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q84) q93
                                                  have q95 := HeckeWeil.Money.NormLemma.tr _ _ _ q94 (HeckeWeil.Money.NormLemma.ticomm q84 q20)
                                                  have q96 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.nmul _ _) q95
                                                  have q97 := HeckeWeil.Money.Translate.nmul (Fintype.card ι) 64
                                                  have q98 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 63)
                                                  have q99 := HeckeWeil.Money.NormLemma.ticomm q3 (HeckeWeil.Money.NormLemma.qp 63 0)
                                                  have q100 := HeckeWeil.Money.NormLemma.tr _ _ _ q97 (HeckeWeil.Money.NormLemma.tr _ _ _ q98 q99)
                                                  have q101 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_le _ _ _ _ q96 q100) hj
                                                  have q108 := fun (q103 : q70 ≤ 0) (q104 : 0 < ε) => have q107 := (fun (q105 : 0 < q3) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q105 q104) q103 :);
                                                    (HeckeWeil.Money.refuteLt _ _ q107 :)
                                                  let q110 := Real.log q11
                                                  let q111 := Real.log q20
                                                  let q113 := Real.log (q20 * q84)
                                                  let q114 := Real.log q5
                                                  let q116 := Real.log q84
                                                  let q118 := Real.log ε⁻¹
                                                  let q127 := HeckeWeil.Money.scale 1 (Real.log q3)
                                                  have q128 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log ε))
                                                  let q129 := Real.log (HeckeWeil.Money.NormLemma.qp 0 1 * q70)
                                                  let q130 := HeckeWeil.Money.scale 1 q129
                                                  let q131 := q130 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                  let q132 := HeckeWeil.Money.scale 1 (Real.log q70)
                                                  let q133 := HeckeWeil.Money.scale 2 (Real.log 1) + q132
                                                  let q134 := HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q133
                                                  have q135 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q131 _ q128)
                                                  let q136 := HeckeWeil.Money.scale 1 q110
                                                  let q137 := HeckeWeil.Money.scale 1 q113
                                                  let q138 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + q137
                                                  let q139 := HeckeWeil.Money.scale 1 q118 + q136 + q138
                                                  let q140 := HeckeWeil.Money.scale 1 q116
                                                  let q141 := HeckeWeil.Money.scale 1 q111 + q140
                                                  let q142 := HeckeWeil.Money.scale 1 q114
                                                  let q143 := q142 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
                                                  let q144 := q141 + q143
                                                  have q145 := HeckeWeil.Money.payLeft _ _ _ (q139 + q144) _ q135
                                                  have q146 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeaf 1 1 q118)
                                                  let q147 := HeckeWeil.Money.scale 2 q118 + q136
                                                  have q148 := HeckeWeil.Money.payLeft 1 (HeckeWeil.Money.scale 1 q118 + q136) q147 q138 q118 q146
                                                  let q149 := q127 + HeckeWeil.Money.scale 2 (Real.log ε)
                                                  let q150 := q149 + q131
                                                  have q151 := HeckeWeil.Money.payRight _ _ _ (q134 + q150) _ (HeckeWeil.Money.payLeft _ _ _ q144 _ q148)
                                                  have q153 := HeckeWeil.Money.payLeft _ _ _ q132 _ (HeckeWeil.Money.payLeaf 2 1 (Real.log 1))
                                                  have q154 := HeckeWeil.Money.payRight 1 q133 (HeckeWeil.Money.scale 3 (Real.log 1) + q132) (HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (Real.log 1) q153
                                                  let q155 := q147 + q138
                                                  let q156 := q155 + q144
                                                  have q157 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q154)
                                                  have q159 := HeckeWeil.Money.payLeaf 7 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 (Real.log 1) + q132) _ q159
                                                  have q161 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q160)
                                                  have q162 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q156 _ (@HeckeWeil.Money.payLeft 1 _ _ q150 _ (@HeckeWeil.Money.payRight 1 q133 _ _ _ q153)))
                                                    (HeckeWeil.Money.payNeg _ _ _ _ q161)
                                                  let q163 := HeckeWeil.Money.scale 8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q133
                                                  have q164 := HeckeWeil.Money.payRight _ _ _ q163 _ (@HeckeWeil.Money.payRight 1 q131 _ q149 _ (@HeckeWeil.Money.payRight 1 _ _ q130 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                  have q167 := HeckeWeil.Money.payRight _ _ _ q155 _ (@HeckeWeil.Money.payRight 1 _ q143 q141 _ (@HeckeWeil.Money.payRight 1 _ _ q142 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                  let q168 := q130 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                  let q169 := q149 + q168
                                                  let q170 := q163 + q169
                                                  let q171 := q141 + (q142 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)))
                                                  let q172 := q155 + q171
                                                  have q173 := HeckeWeil.Money.payLeft _ _ _ q172 _ (@HeckeWeil.Money.payLeft 6 q163 _ q169 _ (@HeckeWeil.Money.payLeft 6 _ _ q133 _ (@HeckeWeil.Money.payLeaf 8 6 _)))
                                                  let q174 := HeckeWeil.Money.scale 14 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q133 + q169 + q172
                                                  have q175 := HeckeWeil.Money.payScale 1 6 (q170 + q172) q174 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q173
                                                  have q176 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q175 (@HeckeWeil.Money.payLeft 1 _ _ q172 _ (@HeckeWeil.Money.payLeft 1 _ _ q169 _ (@HeckeWeil.Money.payRight 1 q133 _ _ _ q153)))
                                                  have q178 := HeckeWeil.Money.payLeft _ _ _ q172 _ (@HeckeWeil.Money.payLeft 7 q134 _ q169 _ (@HeckeWeil.Money.payLeft 7 _ _ q133 _ (@HeckeWeil.Money.payLeaf 7 7 _)))
                                                  let q179 := q134 + q169
                                                  have q180 := HeckeWeil.Money.payScale 1 7 (q179 + q172) q174 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q178
                                                  have q181 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q180 (@HeckeWeil.Money.payLeft 1 _ _ q172 _ (@HeckeWeil.Money.payLeft 1 _ _ q169 _ (@HeckeWeil.Money.payRight 1 q133 _ _ _ q153)))
                                                  have q182 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))
                                                  have q183 := HeckeWeil.Money.payRight 1 q138 (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + q137) q147 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0))
                                                    (HeckeWeil.Money.payLeft _ _ _ q137 _ q182)
                                                  have q184 := HeckeWeil.Money.payRight _ _ _ q179 _ (HeckeWeil.Money.payLeft _ _ _ q171 _ q183)
                                                  have q186 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q179 _ (@HeckeWeil.Money.payLeft 1 q139 _ q171 _ (@HeckeWeil.Money.payRight 1 q138 _ _ _
                                                    (HeckeWeil.Money.payLeft _ _ _ q137 _ q182)))) (@HeckeWeil.Money.payRight 1 _ _ q179 q118 (@HeckeWeil.Money.payLeft 1 _ _ q171 q118 (@HeckeWeil.Money.payLeft 1 _ q147 _ q118 q146)))
                                                  have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q118) _ (HeckeWeil.Money.payLeaf 1 1 q110)
                                                  have q188 := HeckeWeil.Money.payLeft _ _ _ q171 _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q187)
                                                  have q191 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log ε)) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q3))
                                                  have q192 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q168 _ q191)
                                                  let q193 := HeckeWeil.Money.scale 1 q118 + HeckeWeil.Money.scale 2 q110
                                                  let q194 := q193 + q138
                                                  let q195 := q194 + q171
                                                  have q196 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q195 _ q192) (@HeckeWeil.Money.payLeft 1 _ q179 q195 _ (@HeckeWeil.Money.payRight 1 _ q169 q134 _
                                                    (@HeckeWeil.Money.payLeft 1 _ q149 q168 _ q128)))
                                                  have q197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q70))
                                                  have q198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q197
                                                  let q199 := HeckeWeil.Money.scale 0 (Real.log q3) + HeckeWeil.Money.scale 1 (Real.log ε)
                                                  have q200 := HeckeWeil.Money.payLeft _ _ _ (q199 + q168) _ q198
                                                  have q203 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                  have q204 := HeckeWeil.Money.payRight _ _ _ q199 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q203)
                                                  have q205 := HeckeWeil.Money.payLeft _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q204)
                                                  have q206 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 (HeckeWeil.Money.payLeft _ _ _ q195 _ q200)
                                                  have q207 := HeckeWeil.Money.payRight _ _ _ q134 _ (@HeckeWeil.Money.payRight 1 q131 _ q199 q129 (@HeckeWeil.Money.payLeft 1 q130 _ _ q129 (@HeckeWeil.Money.payLeaf 1 1 q129)))
                                                  have q209 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ (HeckeWeil.Money.payLeaf 0 1 q114)
                                                  have q210 := HeckeWeil.Money.payRight _ _ _ q194 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q209)
                                                  let q211 := HeckeWeil.Money.scale 2 q129 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                  let q212 := q134 + (q199 + q211)
                                                  have q213 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
                                                  let q214 := HeckeWeil.Money.scale 0 q114
                                                  have q215 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q214 _ q213)
                                                  have q216 := HeckeWeil.Money.payRight _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q194 _ q215)
                                                  have q217 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q216 (@HeckeWeil.Money.payLeft 1 q212 _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q134 _ (@HeckeWeil.Money.payLeft 1 q199 _ q211 _ q191)))
                                                  have q223 := fun (q218 : 0 < q70) (q219 : 0 ≤ ε) => have q222 := (fun (q220 : q3 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q220 q219) q218 :);
                                                    (HeckeWeil.Money.refuteLe _ _ q222 :)
                                                  let q228 := HeckeWeil.Money.scale 0 q116
                                                  have q229 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payLeaf 0 1 q111)
                                                  let q230 := q214 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
                                                  have q231 := HeckeWeil.Money.payRight _ _ _ q194 _ (HeckeWeil.Money.payLeft _ _ _ q230 _ q229)
                                                  let q232 := q127 + HeckeWeil.Money.scale 1 (Real.log ε)
                                                  let q233 := q134 + (q232 + q211)
                                                  have q234 := HeckeWeil.Money.payRight _ _ _ q194 _ (@HeckeWeil.Money.payLeft 1 _ q141 q230 q116 (@HeckeWeil.Money.payRight 1 q228 q140 _ q116 (@HeckeWeil.Money.payLeaf 0 1 q116)))
                                                  have q235 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q233 _ q231) (HeckeWeil.Money.payRight _ _ _ q233 _ q234)
                                                  let q236 := HeckeWeil.Money.scale 0 q111
                                                  let q237 := q236 + q228 + q230
                                                  have q238 := HeckeWeil.Money.payLeft _ _ _ q237 _ (@HeckeWeil.Money.payRight 1 q138 _ q193 q113 (@HeckeWeil.Money.payRight 1 q137 _ _ q113 (@HeckeWeil.Money.payLeaf 1 1 q113)))
                                                  have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 1 1 q129)
                                                  have q241 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q232 _ q240)
                                                  let q242 := q193 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 127 0)) + HeckeWeil.Money.scale 2 q113)
                                                  have q243 := HeckeWeil.Money.payLeft _ _ _ (q242 + q237) _ q241
                                                  have q244 := HeckeWeil.Money.payRight _ _ _ q242 _ (@HeckeWeil.Money.payLeft 1 _ _ q230 q116 (@HeckeWeil.Money.payRight 1 q228 q140 q236 q116 (@HeckeWeil.Money.payLeaf 0 1 q116)))
                                                  let q245 := q134 + (q232 + q131)
                                                  let q247 := q236 + q140
                                                  have q248 := HeckeWeil.Money.payLeft _ _ _ (q247 + q230) _ (@HeckeWeil.Money.payRight 1 q138 _ q193 q113 (@HeckeWeil.Money.payRight 1 q137 _ _ q113 (@HeckeWeil.Money.payLeaf 1 1 q113)))
                                                  have q249 := HeckeWeil.Money.payRight _ _ _ q245 _ (@HeckeWeil.Money.payRight 1 _ _ q194 q114 (@HeckeWeil.Money.payRight 1 q230 q143 q247 q114 (@HeckeWeil.Money.payLeft 1 q214 q142 _ q114
                                                    (HeckeWeil.Money.payLeaf 0 1 q114))))
                                                  have q251 := HeckeWeil.Money.payRight _ _ _ q245 _ (@HeckeWeil.Money.payRight 1 _ q144 q139 q111 (@HeckeWeil.Money.payLeft 1 q247 q141 q143 q111 (@HeckeWeil.Money.payLeft 1 q236 _ q140 q111
                                                    (HeckeWeil.Money.payLeaf 0 1 q111))))
                                                  have q256 := fun (q109 : q110 ≤ q111) (q112 : q113 ≤ q114) (q115 : q113 = q111 + q116) (q117 : q110 = Real.log (HeckeWeil.Money.NormLemma.qp 127 0) + q118) (q119 : 0 ≤ ε) (q120 : Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 127 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q121 : Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q122 : Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q123 : Real.log 1 = 0) (q124 : HeckeWeil.Money.NormLemma.qp 0 1 * q70 < q84)
                                                    (q125 : q118 = -Real.log ε) => have q152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q145) q151 (HeckeWeil.Money.flipEq _ _ q125) :);
                                                    have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) q157 (HeckeWeil.Money.flipEq _ _ q123) :); have q165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q162
                                                    (HeckeWeil.Money.payLeft _ _ _ q156 _ q164) (@HeckeWeil.Money.flipEq _ _ q122) :); have q166 := (HeckeWeil.Money.stepLL _ _ _ q152 (HeckeWeil.Money.stepLL _ _ _ q158 q165) :);
                                                    have q177 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q170 _ q167) q176 (@HeckeWeil.Money.weakenEq _ _ q121) :);
                                                    have q185 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q181 q184 (@HeckeWeil.Money.flipEq _ _ q120) :); have q189 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q186
                                                    (HeckeWeil.Money.payRight _ _ _ q179 _ q188) (HeckeWeil.Money.flipEq _ _ q117) :); have q190 := (HeckeWeil.Money.stepLL _ _ _ q177 (HeckeWeil.Money.stepLL _ _ _ q185 q189) :);
                                                    have q239 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q235 (HeckeWeil.Money.payRight _ _ _ q233 _ q238) (@HeckeWeil.Money.flipEq q113 _ q115) :); have q250 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (HeckeWeil.Money.payRight _ _ _ q245 _ q248) q249 q112 :); have q252 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q245 q110
                                                    (@HeckeWeil.Money.payLeft 1 q139 q194 _ q110 (HeckeWeil.Money.payLeft _ _ _ q138 _ q187))) q251 q109 :); have q255 := (fun (q126 : 0 < q70) => have q201 := (HeckeWeil.Money.flipEq _ _
                                                    (HeckeWeil.Money.DB.mulLogP _ _ q126) :); have q202 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q196 (HeckeWeil.Money.payLeft _ _ _ q195 _ q200) q201 :);
                                                    have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q206 (HeckeWeil.Money.payLeft _ _ _ q195 _ q207) (@HeckeWeil.Money.flipEq q129 _ (@HeckeWeil.Money.DB.mulLogP _ q70
                                                    (@HeckeWeil.Money.DB.Same.pos q70 _ (HeckeWeil.Money.DB.scaleSame 0 1 q70) q126))) :); have q224 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 63 0 q3)
                                                    (HeckeWeil.Money.protectCut _ q223 q126 q119) :); have q225 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q224) :); have q226 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (HeckeWeil.Money.payRight _ _ _ q212 _ q210) q217 q225 :); have q227 := (HeckeWeil.Money.stepLL _ _ _ q202 (HeckeWeil.Money.stepLL _ _ _ q208 q226) :);
                                                    have q246 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q243 (HeckeWeil.Money.payRight _ _ _ q245 _ q244) (@HeckeWeil.Money.DB.logPosLt _ q84 (@HeckeWeil.Money.DB.Same.pos q70 _
                                                    (HeckeWeil.Money.DB.scaleSame 0 1 q70) q126) q124) :); have q253 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q239 q246) (HeckeWeil.Money.stepLL _ _ _ q250 q252) :);
                                                    have q254 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q166 q190) (HeckeWeil.Money.stepLT _ _ _ q227 q253) :); (HeckeWeil.Money.crash _ q254 :) :);
                                                    (HeckeWeil.Money.refuteLt _ _ q255 :)
                                                  have q257 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 127 0 (ε⁻¹)) q68
                                                  have q263 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payLeaf 0 1 q11)
                                                  have q264 := HeckeWeil.Money.payLeft 1 (HeckeWeil.Money.scale 0 q11 + q41) (q12 + q41) q31 q11 q263
                                                  have q271 := fun (q258 : q14 = q14) (q259 : q17 = q17) (q260 : q16 ≤ q14) (q261 : q17 ≤ q20) => have q265 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q25 q31 q14 q53)
                                                    (HeckeWeil.Money.payNeg _ _ _ _ q264) (HeckeWeil.Money.weakenEq _ _ q258) :); have q266 := (HeckeWeil.Money.stepLL _ _ _ q265 (@HeckeWeil.Money.payLe 1 _ _ _ q17 q17
                                                    (@HeckeWeil.Money.payNeg 1 _ _ q16 (@HeckeWeil.Money.payRight 1 q31 _ _ q16 q45)) (@HeckeWeil.Money.payRight 1 _ _ _ q17 q48) (@HeckeWeil.Money.flipEq q17 q17 q259)) :); have q270 := (fun
                                                    (q262 : q20 < q11) => have q267 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q17 q20 (@HeckeWeil.Money.payRight 1 q31 _ _ q17 q56)
                                                    (@HeckeWeil.Money.payRight 1 q31 q60 _ q20 (HeckeWeil.Money.payRight _ _ _ q27 _ q57)) q261) (@HeckeWeil.Money.payLt 0 _ _ _ q20 q11 (@HeckeWeil.Money.payRight 1 q31 q60 _ q20
                                                    (HeckeWeil.Money.payRight _ _ _ q27 _ q57)) (@HeckeWeil.Money.payLeft 1 _ q25 q31 q11 (@HeckeWeil.Money.payLeft 1 _ q12 q24 q11 (HeckeWeil.Money.payLeaf 0 1 q11))) q262) :);
                                                    have q268 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q16 q14 (@HeckeWeil.Money.payRight 1 _ _ _ q16 q52) (@HeckeWeil.Money.payLeft 1 _ _ _ q14
                                                    (@HeckeWeil.Money.payRight 1 q41 q24 _ q14 (HeckeWeil.Money.payLeaf 0 1 q14))) q260) q267 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q266 q268) :) :);
                                                    (HeckeWeil.Money.refuteLt _ _ q270 :)
                                                  have q272 := HeckeWeil.Money.protectCut _ q271 (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.DB.floorA q14) (HeckeWeil.Money.DB.maxA q17 0)
                                                  have q273 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q11) _ _ _ (HeckeWeil.Money.Bridge.right q20) q257 q272
                                                  have q276 := fun (q1 : ¬Nat.cast #{i | o i j} ≤ ε / 2 * q3) => have q86 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q85 q1) :);
                                                    have q87 := (HeckeWeil.Money.DB.mulPP _ _ q69 (HeckeWeil.Money.stepLT _ _ _ q73 q86) :); have q102 := (HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _
                                                    (HeckeWeil.Money.Bridge.right q5) q87 q101 :); have q274 := (HeckeWeil.Money.protectCut _ q256 q273 (@HeckeWeil.Money.DB.logPosLe _ q5 q87 q101) (HeckeWeil.Money.DB.mulLogP _ _ q87)
                                                    (HeckeWeil.Money.DB.mulLogP _ _ q257) (HeckeWeil.Money.relax _ _ he) (HeckeWeil.Money.LogConst.splitLog 127 1 7 0 rfl) (HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl)
                                                    (HeckeWeil.Money.LogConst.ratLog 0 1) Real.log_one q86 (Real.log_inv ε) :);
                                                    (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q9 q102) (HeckeWeil.Money.protectCut _ q108 q274 he) :)
                                                  exact byContradiction q276), ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @instNeZeroNatHMul _ _ (@Nat.instNeZeroSucc 7) qi1
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 : ℝ := 1 / 2 / Nat.cast (8 * n)
     let q8 := Real.log R⁻¹
     have q9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log R))
     have q10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q9
     let q11 := -R⁻¹
     let q12 : ℝ := Int.cast ⌊q11⌋
     let q13 := -q12
     let q14 := max q13 0
     let q15 := Real.log q14
     let q16 := HeckeWeil.Money.scale 1 q15
     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 126)
     let q18 : ℝ := Nat.cast j.val
     let q19 := ε * (q18 * R)
     let q20 := HeckeWeil.Money.NormLemma.qp 0 249999 * q19
     let q21 := HeckeWeil.Money.scale 1 (Real.log q20)
     let q22 := q16 + q21
     let q23 := HeckeWeil.Money.NormLemma.qp 3 0 * q14
     let q24 := Real.log q23
     let q25 := HeckeWeil.Money.scale 1 q24
     let q26 := q23⁻¹
     let q27 := Real.log q26
     let q28 := q25 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1 q27)
     let q29 := q22 + q28
     have q30 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q29 _ q10)
     have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log R)) _ (HeckeWeil.Money.payLeaf 1 1 q8)
     have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q31
     have q33 := HeckeWeil.Money.payLe _ _ _ _ _ _ q30 (HeckeWeil.Money.payLeft _ _ _ q29 _ q32) (HeckeWeil.Money.flipEq _ _ (Real.log_inv R))
     have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 0 1 q27)
     have q35 := HeckeWeil.Money.payRight _ _ _ q22 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q34)
     let q36 := HeckeWeil.Money.scale 2 q8 + HeckeWeil.Money.scale 2 (Real.log R)
     let q37 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q36
     let q38 := HeckeWeil.Money.scale 0 q27
     let q39 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q38
     have q40 := HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payLeaf 0 1 q24)
     have q41 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q40)
     have q42 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q37 _ q35) (HeckeWeil.Money.payNeg _ _ _ _ q41) (@HeckeWeil.Money.weakenEq q27 _ (@Real.log_inv q23))
     have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
     let q44 := HeckeWeil.Money.scale 0 q24
     let q45 := q22 + (q44 + q39)
     have q46 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q43)
     have q47 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) q46 (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q48 := HeckeWeil.Money.payLeaf 0 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q49 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ q48
     have q50 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q49)
     let q51 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q36
     have q52 := HeckeWeil.Money.payScale 1 2 (q51 + q45) (q37 + q45) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q50
     have q53 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     let q54 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q38
     have q55 := HeckeWeil.Money.payRight 1 q39 q54 q44 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (HeckeWeil.Money.payLeft _ _ _ q38 _ q53)
     have q56 := HeckeWeil.Money.payRight _ _ _ q51 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q55)
     have q57 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q52 q46) q56 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q58 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q33 q42) (HeckeWeil.Money.stepLL _ _ _ q47 q57)
     have q59 := HeckeWeil.Money.payLeft _ _ _ (q44 + q54) _ (@HeckeWeil.Money.payLeft 1 _ q16 q21 q15 (@HeckeWeil.Money.payLeaf 0 1 q15))
     have q60 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q51 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ q55)) (HeckeWeil.Money.payRight _ _ _ q51 _ q59)
     have q65 := fun (q61 : 0 < q26) => have q64 := (fun (q62 : q23 ≤ 0) => have q63 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q23) q62 :); (HeckeWeil.Money.absurdLe _ _ q63 q61 :) :); (HeckeWeil.Money.refuteLe _ _ q64 :)
     have q68 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 R) (HeckeWeil.Money.NormLemma.ti1' (R⁻¹))
     have q69 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q68)
     have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.zceil (1 / R)) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q69)
     have q71 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q70 (HeckeWeil.Money.NormLemma.rr 0)
     have q72 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nceil (1 / R)) q71
     have q73 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 15) q72
     have q74 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q73)
     have q75 := HeckeWeil.Money.NormLemma.tr _ _ _ q74 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q76 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q75
     let q77 := ε * R
     have q78 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q79 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
     have q80 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
     have q81 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
     have q82 := HeckeWeil.Money.NormLemma.tr _ _ _ q79 (HeckeWeil.Money.NormLemma.tr _ _ _ q80 q81)
     have q83 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q82
     have q84 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q83) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
     have q85 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q77) q84
     have q86 := HeckeWeil.Money.NormLemma.ticomm q77 (HeckeWeil.Money.NormLemma.qp 0 999999)
     have q87 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q77 (10 ^ 6)) (HeckeWeil.Money.NormLemma.tr _ _ _ q85 q86)
     have q88 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q87
     have q89 := HeckeWeil.Money.NormLemma.tr _ _ _ q88 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q77) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q77 q77
       (@HeckeWeil.Money.NormLemma.qp_mul 3 0 0 999999 0 249999 rfl) (HeckeWeil.Money.NormLemma.rr q77)))
     have q90 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q18) q89
     have q91 := HeckeWeil.Money.NormLemma.ticomm q18 (HeckeWeil.Money.NormLemma.qp 0 249999 * q77)
     have q92 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 0 249999) q77 q18
     have q93 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 0 249999)
     have q94 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr ε) (HeckeWeil.Money.NormLemma.ticomm R q18)
     have q95 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.tiass ε R q18) q94
     have q96 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q93 q95
     have q97 := HeckeWeil.Money.NormLemma.tr _ _ _ q91 (HeckeWeil.Money.NormLemma.tr _ _ _ q92 q96)
     have q98 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q76 (HeckeWeil.Money.NormLemma.tr _ _ _ q90 q97)
     have q99 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     have q100 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q101 := 1 / (16 * Nat.cast ⌈1 / R⌉₊) + q18 * (4 * buffer ε R)
     let q104 := HeckeWeil.Money.NormLemma.qp 15 0 * q14
     let q105 := Real.log q104
     let q106 := q104⁻¹
     let q107 := Real.log q106
     let q108 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + HeckeWeil.Money.scale 1 q107
     have q109 := HeckeWeil.Money.payLeft _ _ _ q108 _ (HeckeWeil.Money.payLeaf 1 1 q105)
     let q110 := HeckeWeil.Money.NormLemma.qp 7 0 * q14
     let q111 := q110⁻¹
     let q112 := Real.log q111
     let q113 := HeckeWeil.Money.scale 1 q112
     let q114 := HeckeWeil.Money.NormLemma.qp 0 1 * q111
     let q115 := Real.log q114
     let q116 := HeckeWeil.Money.scale 1 q115
     let q117 := q116 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
     let q118 := q113 + q117
     let q119 := Real.log q110
     let q120 := HeckeWeil.Money.scale 1 q119
     let q121 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + q16
     let q122 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + (q120 + q121)
     have q123 := HeckeWeil.Money.payRight _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q109)
     have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 1 1 q107)
     let q125 := HeckeWeil.Money.scale 2 q105
     have q126 := HeckeWeil.Money.payLeft _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q125 _ q124)
     have q127 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q123) (HeckeWeil.Money.payRight _ _ _ q122 _ q126) (@HeckeWeil.Money.flipEq q107 _ (@Real.log_inv q104))
     let q128 := HeckeWeil.Money.scale 2 q107
     let q129 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q128
     let q130 := q125 + q129
     have q131 := HeckeWeil.Money.payRight _ _ _ q130 _ (@HeckeWeil.Money.payLeft 1 _ q113 q117 q112 (@HeckeWeil.Money.payLeaf 0 1 q112))
     have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1 _ q120 q121 q119
       (@HeckeWeil.Money.payLeaf 0 1 q119))
     let q133 := HeckeWeil.Money.scale 0 q112
     let q134 := q130 + (q133 + q117)
     have q135 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q132)
     have q136 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q122 _ q131) q135 (@HeckeWeil.Money.weakenEq q112 _ (@Real.log_inv q110))
     have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
     let q138 := HeckeWeil.Money.scale 0 q119
     let q139 := q138 + q121
     have q140 := HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q137)
     let q141 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q139
     have q142 := HeckeWeil.Money.payLe _ _ _ _ _ _ q140 (HeckeWeil.Money.payZero 1 (q141 + q134)) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
     have q143 := HeckeWeil.Money.payRight _ _ _ q130 _ (@HeckeWeil.Money.payRight 1 _ q117 q133 _ (@HeckeWeil.Money.payRight 1 _ _ q116 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
     have q144 := HeckeWeil.Money.payLeaf 3 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q145 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q144
     let q146 := q133 + (q116 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)))
     let q147 := q130 + q146
     have q148 := HeckeWeil.Money.payLeft _ _ _ q147 _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q145)
     have q149 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q141 _ _ _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q137)) (HeckeWeil.Money.payNeg _ _ _ _ q148)
     have q150 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q141 _ q143) q149 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 1))
     have q151 := HeckeWeil.Money.payLeft _ _ _ q146 _ (@HeckeWeil.Money.payRight 1 _ q129 q125 _ (@HeckeWeil.Money.payLeft 1 _ _ q128 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
     let q152 := HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q139
     have q153 := HeckeWeil.Money.payLeaf 3 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q153
     let q155 := q125 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q128)
     let q156 := q155 + q146
     have q157 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q154)
     let q158 := HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q139 + q156
     have q159 := HeckeWeil.Money.payScale 1 4 (q152 + q156) q158 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q157
     have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 2 1 (Real.log 1))
     have q161 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q160)
     have q162 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q152 _ q151) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 q161) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl))
     have q163 := HeckeWeil.Money.stepLL _ _ _ q142 (HeckeWeil.Money.stepLL _ _ _ q150 q162)
     have q164 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q127 q136) q163
     have q165 := HeckeWeil.Money.payLeaf 4 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q165
     have q167 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q166)
     have q168 := HeckeWeil.Money.payScale 1 3 (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q139 + q156) q158 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q167
     have q169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ (@HeckeWeil.Money.payRight 1 q121 _ q138 _
       (@HeckeWeil.Money.payLeft 1 _ _ q16 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
     have q170 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q168 q161) (HeckeWeil.Money.payLeft _ _ _ q156 _ q169) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
     have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 1 q115)
     have q172 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q171)
     let q173 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + (q138 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + q16))
     have q174 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
     let q175 := HeckeWeil.Money.scale 0 q115
     have q176 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payRight _ _ _ q175 _ q174)
     have q177 := HeckeWeil.Money.payRight _ _ _ q173 _ (HeckeWeil.Money.payRight _ _ _ q155 _ q176)
     let q178 := q175 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
     have q179 := HeckeWeil.Money.payLeft _ _ _ q178 _ (HeckeWeil.Money.payLeaf 0 1 q112)
     have q180 := HeckeWeil.Money.payRight _ _ _ q173 _ (HeckeWeil.Money.payRight _ _ _ q155 _ q179)
     have q181 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 15 0 q14) (HeckeWeil.Money.DB.maxB q13 0)
     have q182 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q104) q181
     have q183 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q18)
     have q184 := HeckeWeil.Money.DB.mulNN _ _ q183 (HeckeWeil.Money.relax _ _ hR)
     have q185 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ he) q184
     have q186 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 249999 q19) q185
     have q187 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q188 := HeckeWeil.Money.NormLemma.tr _ _ _ q187 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
     have q189 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q188
     have q190 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
     have q191 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q189 q190)
     have q192 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q110 (@HeckeWeil.Money.Translate.nmul _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q14 (@HeckeWeil.Money.NormLemma.qp_nat 7) q72))
     have q193 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q191 q192
     have q194 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q193
     have q195 := HeckeWeil.Money.Translate.r_le _ q101 _ _ q194 q98
     have q200 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
     let q201 := HeckeWeil.Money.scale 0 q15
     have q202 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q200)
     have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ q202
     let q204 := q113 + q178
     let q205 := q155 + q204
     have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ (HeckeWeil.Money.payLeaf 0 1 q15)
     have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q138 _ q206)
     have q208 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q205 _ q203) (HeckeWeil.Money.payLeft _ _ _ q205 _ q207)
     let q209 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + q201
     have q210 := HeckeWeil.Money.payLeft _ _ _ q209 _ (HeckeWeil.Money.payLeaf 0 1 q119)
     have q211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ q210
     have q216 := fun (q212 : 0 < q111) => have q215 := (fun (q213 : q110 ≤ 0) => have q214 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q110) q213 :); (HeckeWeil.Money.absurdLe _ _ q214 q212 :) :);
       (HeckeWeil.Money.refuteLe _ _ q215 :)
     have q221 := fun (q217 : 0 < q114) => have q220 := (fun (q218 : q111 ≤ 0) => have q219 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 0 1 q111) q218 :); (HeckeWeil.Money.absurdLe _ _ q219 q217 :) :);
       (HeckeWeil.Money.refuteLe _ _ q220 :)
     have q225 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
     let q226 := HeckeWeil.Money.scale 1 q105
     have q227 := HeckeWeil.Money.payRight _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q225)
     let q228 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + (q120 + q209)
     have q229 := HeckeWeil.Money.payRight _ _ _ q228 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q227)
     have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ (HeckeWeil.Money.payLeaf 0 1 q15)
     have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q120 _ q230)
     have q232 := HeckeWeil.Money.payLeft _ _ _ (q226 + q129 + q204) _ q231
     have q237 := fun (q233 : 0 < q110) => have q236 := (fun (q234 : q14 ≤ 0) => have q235 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 7 0 q14) q234 :); (HeckeWeil.Money.absurdLe _ _ q235 q233 :) :);
       (HeckeWeil.Money.refuteLe _ _ q236 :)
     have q241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 1 q115)
     have q242 := HeckeWeil.Money.payRight _ _ _ (q226 + q108) _ (HeckeWeil.Money.payRight _ _ _ q113 _ q241)
     let q245 := HeckeWeil.Money.scale 250000 q20
     let q246 := HeckeWeil.Money.scale 1 q19
     let q248 := q106 + q20
     let q252 := HeckeWeil.Money.scale 250000 q114
     let q253 := q252 + HeckeWeil.Money.scale 250000 q106
     let q254 := HeckeWeil.Money.scale 0 q19
     let q255 := HeckeWeil.Money.scale 250000 q248
     let q256 := q245 + q255
     let q257 := q254 + q256
     let q258 := q253 + q257
     let q259 := q246 + q256
     have q260 := HeckeWeil.Money.payScale 1 1 q258 (q253 + q259) q19 (@HeckeWeil.Money.payRight 1 _ _ _ q19 (@HeckeWeil.Money.payLeft 1 _ q246 _ q19 (@HeckeWeil.Money.payLeaf 0 1 q19)))
     have q261 := HeckeWeil.Money.payRight _ _ _ q254 _ (@HeckeWeil.Money.payLeft 250000 q245 _ q255 q20 (@HeckeWeil.Money.payLeaf 250000 250000 q20))
     have q262 := HeckeWeil.Money.payScale 1 250000 q258 (q253 + (q254 + (HeckeWeil.Money.scale 500000 q20 + q255))) q20 (HeckeWeil.Money.payRight _ _ _ q253 _ q261)
     have q264 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 250000 _ q253 q257 q106 (@HeckeWeil.Money.payRight 250000 _ _ q252 q106 (@HeckeWeil.Money.payLeaf 0 250000 q106))) (HeckeWeil.Money.payRight _ _ _ q253 _ q261)
     have q265 := HeckeWeil.Money.payRight _ _ _ q254 _ (@HeckeWeil.Money.payRight 250000 q255 _ q245 q248 (@HeckeWeil.Money.payLeaf 250000 250000 q248))
     let q266 := HeckeWeil.Money.scale 0 q106
     have q267 := HeckeWeil.Money.payRight _ _ _ (q252 + q266) _ q265
     let q270 := HeckeWeil.Money.scale 500000 q114 + q266
     have q271 := HeckeWeil.Money.payLeft _ _ _ q256 _ (HeckeWeil.Money.payLeaf 0 1 q19)
     have q273 := HeckeWeil.Money.payLeft _ _ _ q259 _ (@HeckeWeil.Money.payLeft 250000 q252 _ q266 q114 (@HeckeWeil.Money.payLeaf 250000 250000 q114))
     have q274 := HeckeWeil.Money.payLeft _ _ _ q259 _ (@HeckeWeil.Money.payRight 250000 q266 _ q252 q106 (@HeckeWeil.Money.payLeaf 0 250000 q106))
     have q278 := fun (q244 : q245 = q246) (q247 : q248 = q248) (q249 : q248 < q114) (q250 : 0 ≤ q19) => have q263 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q262 (HeckeWeil.Money.flipEq _ _ q244) :);
       have q268 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q264 q267 (HeckeWeil.Money.flipEq _ _ q247) :); have q269 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q267 (@HeckeWeil.Money.payLeft 250000 _ _ q257 q114
       (@HeckeWeil.Money.payLeft 250000 q252 _ q266 q114 (@HeckeWeil.Money.payLeaf 250000 250000 q114))) q249 :); have q272 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q270 + q257))
       (HeckeWeil.Money.payRight _ _ _ q270 _ q271) q250 :); have q277 := (fun (q251 : q114 ≤ q106) => have q275 := (HeckeWeil.Money.stepLL _ _ _ q272 (HeckeWeil.Money.payLe _ _ _ _ _ _ q273 q274 q251) :);
       have q276 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q263 q268) (HeckeWeil.Money.stepTL _ _ _ q269 q275) :); (HeckeWeil.Money.crash _ q276 :) :); (HeckeWeil.Money.refuteLe _ _ q277 :)
     have q285 := fun (q103 : ¬q6 ≤ r j) => have q196 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q195 q103) :); have q197 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.addNN _ _ q182 q186) q196 :);
       have q198 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q197) :); have q199 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q173 _ q172)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q177 q180) q198 :); have q222 := (HeckeWeil.Money.protectCut _ q216 (HeckeWeil.Money.protectCut _ q221 q197) :); have q223 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q222) :);
       have q224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q208 (HeckeWeil.Money.payLeft _ _ _ q205 _ q211) q223 :); have q238 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 15 0 q14) (HeckeWeil.Money.protectCut _ q237 q222) :);
       have q239 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q238) :); have q240 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q205 _ q105 (@HeckeWeil.Money.payLeft 1 _ q155 q204 q105
       (@HeckeWeil.Money.payLeft 1 _ q125 _ q105 (HeckeWeil.Money.payLeaf 1 1 q105)))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q229 q232) q239 :); have q243 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q104) q238 :);
       have q279 := (HeckeWeil.Money.protectCut _ q278 (HeckeWeil.Money.DB.mulScale 0 249999 q19) (HeckeWeil.Money.NormLemma.rr q248) q196 q185 :); have q280 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q106) _ _ _
       (HeckeWeil.Money.Bridge.right q114) q243 q279 :); have q281 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q122 q107 (@HeckeWeil.Money.payLeft 1 _ _ q204 q107
       (@HeckeWeil.Money.payRight 1 q108 q129 q226 q107 q124))) (HeckeWeil.Money.payRight _ _ _ q122 _ q242) q280 :); have q282 := (HeckeWeil.Money.stepLT _ _ _ q224 (HeckeWeil.Money.stepLT _ _ _ q240 q281) :);
       have q283 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q170 q199) q282 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q164 q283) :)
     have q287 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 999999 q77) (HeckeWeil.Money.DB.mulPP _ _ he hR)
     have q289 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q26 (HeckeWeil.Money.NormLemma.rr 1) (@HeckeWeil.Money.NormLemma.co _ _ q23 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q14
       (HeckeWeil.Money.NormLemma.qp_nat 3) q72))) (HeckeWeil.Money.NormLemma.ti1' q26)
     have q290 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q289
     have q291 := HeckeWeil.Money.Translate.r_le (q101 + buffer ε R) _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ q248 _ _ q98 q87) q290
     have q295 := HeckeWeil.Money.payLeft _ _ _ (q25 + q39) _ (@HeckeWeil.Money.payRight 1 q21 _ q201 _ (@HeckeWeil.Money.payLeaf 1 1 _))
     let q296 := HeckeWeil.Money.scale 2 q8 + HeckeWeil.Money.scale 1 (Real.log R)
     let q297 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q296
     have q298 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ q49))) (HeckeWeil.Money.payRight _ _ _ q297 _ q295)
     have q301 := @AddTorsor.nonempty (Grid d) (Grid d) (AddSubgroup.toAddGroup (grid d)) (AddGroup.instAddTorsor (Grid d))
     let q310 := HeckeWeil.Money.scale 4 q106
     let q313 := HeckeWeil.Money.scale 4 q20
     let q322 := HeckeWeil.Money.scale 0 q248
     let q324 := HeckeWeil.Money.scale 8 q106
     let q328 := HeckeWeil.Money.scale 8 q20
     let q329 := q328 + q322
     let q346 := HeckeWeil.Money.scale 2 q248
     let q347 := q328 + q346
     let q374 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q107
     have q379 := fun (q373 : q374 < Real.log R) (q375 : 0 < R) => have q378 := (fun (q376 : R ≤ q310) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ R _ (HeckeWeil.Money.Bridge.right R) _ q310 q374
       (@HeckeWeil.Money.Bridge.dyadic _ q106 q107 (HeckeWeil.Money.Bridge.right q106) 2) q375 q376) q373 :); (HeckeWeil.Money.refuteLe _ _ q378 :)
     let q389 := HeckeWeil.Money.scale 5000 q105
     have q390 := HeckeWeil.Money.payLeft _ _ _ q389 _ (HeckeWeil.Money.payLeaf 5000 5000 (Real.log R))
     let q391 := HeckeWeil.Money.scale 5000 q15
     let q392 := HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + (q391 + HeckeWeil.Money.scale 5000 q107)
     let q393 := HeckeWeil.Money.scale 5000 (Real.log 1) + HeckeWeil.Money.scale 5000 q8
     let q394 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q393
     have q395 := HeckeWeil.Money.payRight _ _ _ q394 _ (HeckeWeil.Money.payLeft _ _ _ q392 _ q390)
     have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 5000 5000 q8)
     have q397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q396
     let q398 := HeckeWeil.Money.scale 10000 (Real.log R) + q389
     have q399 := HeckeWeil.Money.payLeft _ _ _ (q398 + q392) _ q397
     have q401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (@HeckeWeil.Money.payRight 5000 _ _ q391 q107 (@HeckeWeil.Money.payLeaf 0 5000 q107))
     let q402 := HeckeWeil.Money.scale 5000 (Real.log 1) + HeckeWeil.Money.scale 10000 q8
     let q403 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q402
     have q404 := HeckeWeil.Money.payRight _ _ _ q403 _ (HeckeWeil.Money.payRight _ _ _ q398 _ q401)
     have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log R)) _ (HeckeWeil.Money.payLeaf 0 5000 q105)
     let q406 := HeckeWeil.Money.scale 0 q107
     let q407 := HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + (q391 + q406)
     have q408 := HeckeWeil.Money.payRight _ _ _ q403 _ (HeckeWeil.Money.payLeft _ _ _ q407 _ q405)
     have q410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 q8) _ (HeckeWeil.Money.payLeaf 5000 5000 (Real.log 1))
     have q411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q410
     let q412 := HeckeWeil.Money.scale 10000 (Real.log R) + HeckeWeil.Money.scale 0 q105
     let q413 := q412 + q407
     have q415 := HeckeWeil.Money.payLeaf 69310000 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q416 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q415
     have q417 := HeckeWeil.Money.payLeft _ _ _ q413 _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q416)
     let q418 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q402
     have q419 := HeckeWeil.Money.payScale 5000 4 (q418 + q413) (q403 + q413) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q417
     have q420 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q419 (HeckeWeil.Money.payLeft _ _ _ q413 _ q411)
     have q421 := HeckeWeil.Money.payRight _ _ _ q418 _ (@HeckeWeil.Money.payRight 5000 q407 _ q412 _ (@HeckeWeil.Money.payLeft 5000 _ _ _ _ (@HeckeWeil.Money.payLeaf 5000 5000 _)))
     have q424 := HeckeWeil.Money.payLeaf 5000 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))
     let q425 := q201 + q406
     have q426 := HeckeWeil.Money.payRight _ _ _ q412 _ (HeckeWeil.Money.payLeft _ _ _ q425 _ q424)
     have q427 := HeckeWeil.Money.payLeft _ _ _ q406 _ (HeckeWeil.Money.payLeaf 0 5000 q15)
     have q428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q427
     have q429 := HeckeWeil.Money.payRight _ _ _ q418 _ (HeckeWeil.Money.payRight _ _ _ q412 _ q428)
     have q430 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q418 _ q426) q429
     have q432 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 48045692 1)
     let q433 := q398 + (HeckeWeil.Money.scale 5000 (Real.log (HeckeWeil.Money.NormLemma.qp 15 0)) + q425)
     have q434 := HeckeWeil.Money.payLeft _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q432)
     let q435 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q402 + q433
     have q436 := HeckeWeil.Money.payScale 6932 6931 q435 (q418 + q433) 1 q434
     have q437 := HeckeWeil.Money.payLeaf 69310000 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q438 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q437
     have q439 := HeckeWeil.Money.payLeft _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q438)
     let q440 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 138630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q402 + q433
     have q441 := HeckeWeil.Money.payScale 6932 10000 q435 q440 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q439
     have q443 := HeckeWeil.Money.payLeaf 69320000 69310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q443
     have q445 := HeckeWeil.Money.payLeft _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q444)
     let q446 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q402 + q433
     have q447 := HeckeWeil.Money.payScale 6931 10000 q446 q440 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q445
     have q448 := HeckeWeil.Money.payScale 6931 6932 q446 (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q402 + q433) 1 (@HeckeWeil.Money.payLeft 48045692 _ _ q433 _
       (@HeckeWeil.Money.payLeft 48045692 _ _ q402 _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1))))
     have q449 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q396
     let q450 := HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 69320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q393
     have q451 := HeckeWeil.Money.payRight _ _ _ q450 _ (@HeckeWeil.Money.payRight 5000 _ q407 q398 q15 (@HeckeWeil.Money.payRight 5000 q425 _ _ q15 q427))
     have q453 := HeckeWeil.Money.payLeaf 69320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ q453
     let q455 := HeckeWeil.Money.scale 5000 (Real.log R) + q389
     let q456 := q455 + q407
     have q457 := HeckeWeil.Money.payLeft _ _ _ q456 _ (HeckeWeil.Money.payLeft _ _ _ q393 _ q454)
     have q458 := HeckeWeil.Money.payScale 5000 2 (q450 + q456) (q394 + q456) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q457
     have q459 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q458 (@HeckeWeil.Money.payRight 5000 q456 _ q394 q107 (@HeckeWeil.Money.payRight 5000 q407 q392 q455 q107 q401))
     have q464 := fun (q380 : q8 ≤ q15) (q381 : q105 = Real.log (HeckeWeil.Money.NormLemma.qp 15 0) + q15) (q382 : Real.log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q383 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q384 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q385 : Real.log 1 = 0) (q386 : q107 = -q105) (q387 : q8 = -Real.log R) => have q400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q395) q399
       (HeckeWeil.Money.flipEq _ _ q387) :); have q409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q404 (HeckeWeil.Money.payNeg _ _ _ _ q408) (@HeckeWeil.Money.weakenEq q107 _ q386) :); have q414 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 5000 _) (HeckeWeil.Money.payLeft _ _ _ q413 _ q411) (HeckeWeil.Money.flipEq _ _ q385) :); have q422 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q420 q421 (@HeckeWeil.Money.flipEq _ _ q382) :);
       have q423 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q400 q409) (HeckeWeil.Money.stepLL _ _ _ q414 q422) :); have q431 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q430 (@HeckeWeil.Money.payRight 5000 _ _ q418 q105
       (@HeckeWeil.Money.payLeft 5000 q412 q398 _ q105 q405)) (@HeckeWeil.Money.flipEq q105 _ q381) :); have q442 := (HeckeWeil.Money.stepLT _ _ _ q431 (HeckeWeil.Money.payLt _ _ _ _ _ _ q436 q441 q384) :);
       have q452 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q433 _ q449) q451 q380 :); have q463 := (fun (q388 : Real.log R ≤ q374) => have q460 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 5000 _ _ q450 _ (@HeckeWeil.Money.payLeft 5000 _ q398 q407 _ q390)) q459 q388 :); have q461 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q447 q448 q383)
       (HeckeWeil.Money.stepLL _ _ _ q452 q460) :); have q462 := (HeckeWeil.Money.stepLT _ _ _ q423 (HeckeWeil.Money.stepTT _ _ _ q442 q461) :); (HeckeWeil.Money.crash _ q462 :) :); (HeckeWeil.Money.refuteLe _ _ q463 :)
     have q465 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame R) hR
     have q471 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q11) _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹))
     let q472 := HeckeWeil.Money.scale 1 q12
     let q473 := HeckeWeil.Money.scale 1 q14
     let q474 := HeckeWeil.Money.scale 1 q13 + q473
     let q475 := q472 + q474
     have q476 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q475 _ q471)
     have q478 := HeckeWeil.Money.payLeft _ _ _ q474 _ (HeckeWeil.Money.payLeaf 1 1 q12)
     let q479 := HeckeWeil.Money.scale 2 q12
     let q480 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 0 q11
     have q481 := HeckeWeil.Money.payRight 1 q475 (q479 + q474) q480 q12 q478
     have q482 := HeckeWeil.Money.payLeft _ _ _ q473 _ (HeckeWeil.Money.payLeaf 1 1 q13)
     let q483 := HeckeWeil.Money.scale 2 q13 + q473
     have q484 := HeckeWeil.Money.payRight 1 q474 q483 q479 q13 q482
     have q486 := HeckeWeil.Money.payLeft _ _ _ q483 _ (HeckeWeil.Money.payLeaf 1 1 q12)
     let q487 := q472 + q483
     have q488 := HeckeWeil.Money.payRight 1 q487 (q479 + q483) q480 q12 q486
     have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 R⁻¹) _ (HeckeWeil.Money.payLeaf 0 1 q11)
     have q491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q13) _ (HeckeWeil.Money.payLeaf 1 1 q14)
     let q492 := HeckeWeil.Money.scale 0 R⁻¹ + HeckeWeil.Money.scale 1 q11
     have q493 := HeckeWeil.Money.payRight _ _ _ q492 _ (HeckeWeil.Money.payRight _ _ _ q472 _ q491)
     have q498 := fun (q466 : q11 = q11) (q467 : q13 = q13) (q468 : q12 ≤ q11) (q469 : q13 ≤ q14) => have q477 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q11 (@HeckeWeil.Money.payRight 1 _ _ _ q11
       (@HeckeWeil.Money.payLeaf 0 1 q11))) q476 (HeckeWeil.Money.weakenEq _ _ q466) :); have q485 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q481) (HeckeWeil.Money.payRight _ _ _ q480 _ q484)
       (HeckeWeil.Money.flipEq _ _ q467) :); have q490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q488 (HeckeWeil.Money.payLeft _ _ _ q487 _ q489) q468 :); have q494 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 1 q475 q487 _ q13 (@HeckeWeil.Money.payRight 1 q474 q483 q472 q13 q482)) q493 q469 :); have q497 := (fun (q470 : q14 < R⁻¹) => have q495 := (HeckeWeil.Money.stepLT _ _ _ q494
       (@HeckeWeil.Money.payLt 0 _ _ _ q14 _ q493 (@HeckeWeil.Money.payLeft 1 q492 _ q475 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1 (R⁻¹)))) q470) :); have q496 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q477 q485) (HeckeWeil.Money.stepLT _ _ _ q490 q495) :); (HeckeWeil.Money.crash _ q496 :) :); (HeckeWeil.Money.refuteLt _ _ q497 :)
     have q499 := HeckeWeil.Money.protectCut _ q498 (HeckeWeil.Money.NormLemma.rr q11) (HeckeWeil.Money.NormLemma.rr q13) (HeckeWeil.Money.DB.floorA q11) (HeckeWeil.Money.DB.maxA q13 0)
     have q500 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (R⁻¹)) _ _ _ (HeckeWeil.Money.Bridge.right q14) q465 q499
     have q505 := fun (q501 : 0 < q23) => have q504 := (fun (q502 : q14 ≤ 0) => have q503 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 3 0 q14) q502 :); (HeckeWeil.Money.absurdLe _ _ q503 q501 :) :);
       (HeckeWeil.Money.refuteLe _ _ q504 :)
     let q529 := HeckeWeil.Money.scale 500000 q106
     let q531 := HeckeWeil.Money.scale 0 q20
     let q533 := q246 + q245
     let q536 := HeckeWeil.Money.scale 2 q19
     let q537 := q536 + q531
     have q544 := HeckeWeil.Money.payRight _ _ _ q536 _ (HeckeWeil.Money.payLeaf 0 250000 q20)
     let q545 := q536 + q245
     let q547 := HeckeWeil.Money.scale 750000 q106
     let q567 := HeckeWeil.Money.scale 125000 q248
     let q578 := HeckeWeil.Money.scale 1000000 q106
     have q582 := HeckeWeil.Money.payLeft _ _ _ q245 _ (HeckeWeil.Money.payLeaf 1 1 q19)
     let q599 := HeckeWeil.Money.NormLemma.qp 0 999999 * q77
     let q600 := HeckeWeil.Money.scale 1000000 q599
     let q602 := q248 + q599
     let q607 := HeckeWeil.Money.scale 1000000 q248
     have q608 := HeckeWeil.Money.payLeft _ _ _ q607 _ (HeckeWeil.Money.payLeaf 0 1000000 q20)
     let q609 := HeckeWeil.Money.scale 1000000 q602
     let q610 := HeckeWeil.Money.scale 1000000 q26
     let q611 := q609 + q610
     let q612 := HeckeWeil.Money.scale 1 q77 + q600
     let q613 := q578 + q612
     have q614 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payLeft _ _ _ q611 _ q608)
     have q615 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1000000 _ _ _ q106 (@HeckeWeil.Money.payLeft 1000000 q266 q578 _ q106 (@HeckeWeil.Money.payLeaf 0 1000000 q106))) q614
     have q616 := HeckeWeil.Money.payLeft _ _ _ q611 _ (@HeckeWeil.Money.payRight 1000000 q607 _ q531 q248 (@HeckeWeil.Money.payLeaf 1000000 1000000 q248))
     let q617 := q266 + q612
     let q619 := q531 + HeckeWeil.Money.scale 2000000 q248 + q611
     have q620 := HeckeWeil.Money.payLeft _ _ _ q619 _ (@HeckeWeil.Money.payRight 1 _ q612 q266 q77 (@HeckeWeil.Money.payLeft 1 _ _ q600 q77 (@HeckeWeil.Money.payLeaf 0 1 q77)))
     let q621 := q266 + (HeckeWeil.Money.scale 0 q77 + q600)
     let q622 := q621 + q619
     have q623 := HeckeWeil.Money.payScale 1 1 q622 (q617 + q619) q77 q620
     have q624 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q77) _ (HeckeWeil.Money.payLeaf 1000000 1000000 q599)
     have q625 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q266 _ q624)
     have q626 := HeckeWeil.Money.payScale 1 1000000 q622 (q266 + (HeckeWeil.Money.scale 0 q77 + HeckeWeil.Money.scale 2000000 q599) + q619) q599 q625
     have q628 := HeckeWeil.Money.payLeft _ _ _ q610 _ (HeckeWeil.Money.payLeaf 1000000 1000000 q602)
     let q629 := q531 + q607
     have q630 := HeckeWeil.Money.payRight _ _ _ q621 _ (HeckeWeil.Money.payRight _ _ _ q629 _ q628)
     have q633 := HeckeWeil.Money.payRight _ _ _ q629 _ (@HeckeWeil.Money.payRight 1000000 q610 _ q609 q26 (@HeckeWeil.Money.payLeaf 1000000 1000000 q26))
     let q635 := q629 + (q609 + HeckeWeil.Money.scale 2000000 q26)
     have q636 := HeckeWeil.Money.payLeft _ _ _ q635 _ (@HeckeWeil.Money.payRight 1 _ q612 q266 q77 (@HeckeWeil.Money.payLeft 1 _ _ q600 q77 (@HeckeWeil.Money.payLeaf 0 1 q77)))
     have q638 := HeckeWeil.Money.payLeft _ _ _ q612 _ (HeckeWeil.Money.payLeaf 0 1000000 q106)
     have q644 := fun (q597 : q248 = q248) (q598 : q600 = HeckeWeil.Money.scale 1 q77) (q601 : q602 = q602) (q603 : q602 ≤ q26) (q604 : 0 < q77) (q605 : 0 < q106) => have q618 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q615
       (HeckeWeil.Money.payRight _ _ _ q617 _ q616) (HeckeWeil.Money.flipEq _ _ q597) :); have q627 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q623 q626 (HeckeWeil.Money.flipEq _ _ q598) :); have q631 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payPlus 1000000 _ q622 _ q248 q599 (@HeckeWeil.Money.payRight 1000000 _ q619 q621 q248 q616) q625) q630 (HeckeWeil.Money.flipEq _ _ q601) :); have q632 := (HeckeWeil.Money.stepLL _ _ _ q618
       (HeckeWeil.Money.stepLL _ _ _ q627 q631) :); have q634 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q630 (HeckeWeil.Money.payRight _ _ _ q621 _ q633) q603 :); have q637 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 1 _) q636 q604 :); have q639 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1000000 (q617 + q635)) (HeckeWeil.Money.payLeft _ _ _ q635 _ q638) q605 :); have q643 := (fun (q606 : q26 ≤ q20) =>
       have q640 := (HeckeWeil.Money.stepTL _ _ _ q639 (@HeckeWeil.Money.payLe 1000000 _ _ _ q26 q20 (@HeckeWeil.Money.payRight 1000000 _ q635 q613 q26 q633) q614 q606) :); have q641 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ q634 q637) q640 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q632 q641) :) :); (HeckeWeil.Money.refuteLe _ _ q643 :)
     have q648 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q297 _ q8 (@HeckeWeil.Money.payRight 1 _ q296 _ q8 (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (HeckeWeil.Money.payLeaf 1 1 q8))))
       (@HeckeWeil.Money.payRight 1 _ q29 _ q15 (@HeckeWeil.Money.payLeft 1 _ q22 q28 q15 (@HeckeWeil.Money.payLeft 1 q201 q16 q21 q15 (HeckeWeil.Money.payLeaf 0 1 q15)))) q500
     exact fun (q1 : Grid d) => let q302 := ((Function.invFun (fun (t : Grid d) (a : Grid (OfNat.ofNat (nat_lit 8) * ⌈OfNat.ofNat (nat_lit 1) / R⌉₊)) => dist t.val a.val ≤ q101) fun (a : Grid (OfNat.ofNat (nat_lit 8) * ⌈OfNat.ofNat
       (nat_lit 1) / R⌉₊)) => dist q1.val a.val ≤ q101).val :); let q306 := (dist q1.val q302 :); let q317 := (HeckeWeil.Money.scale 2 q306 :); let q318 := (q317 + HeckeWeil.Money.scale 2 R :); have q339 := (HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 0 R) _ (HeckeWeil.Money.payLeaf 2 2 q306) :); let q349 := (q317 + HeckeWeil.Money.scale 0 R :); have q369 := (@Exists.intro (Grid d) (fun a => code a = code q1) q1 (@rfl (Grid (8 * n) → Prop) (code q1)) :);
       let q526 := (HeckeWeil.Money.scale 125000 q306 :); let q527 := (q526 + HeckeWeil.Money.scale 125000 R :); have q561 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 R) _ (HeckeWeil.Money.payLeaf 125000 125000 q306) :);
       let q569 := (q526 + HeckeWeil.Money.scale 0 R :); have q580 := (HeckeWeil.Money.payRight _ _ _ q526 _ (HeckeWeil.Money.payLeaf 0 125000 R) :); have q652 := (fun (q3 : Grid (8 * n)) (q4 : dist q1.val q3.val ≤ q6) =>
       have q66 := (@dist_nonneg Pt NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace q1.val q3.val :); let q67 := (dist q1.val q3.val :); have q102 := (HeckeWeil.Money.Translate.r_le _ q101 _ _
       (HeckeWeil.Money.NormLemma.rr q67) q98 :); have q286 := (HeckeWeil.Money.Translate.yes _ _ q102 (LE.le.trans q4 (byContradiction q285)) :); have q288 := (HeckeWeil.Money.DB.addNP _ _ (HeckeWeil.Money.stepLL _ _ _ q66 q286) q287 :);
       have q292 := (HeckeWeil.Money.stepTL _ _ _ q288 (HeckeWeil.Money.Translate.yes _ _ q291 (hr j)) :); have q293 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q65 q292) :);
       have q294 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q60 (@HeckeWeil.Money.payRight 1 _ _ q51 q24 (@HeckeWeil.Money.payRight 1 _ _ _ q24 q40)) (HeckeWeil.Money.flipEq _ _ q293) :); let q303 := (dist q302 q3.val :);
       let q304 := (q67 + q303 :); let q314 := (HeckeWeil.Money.scale 2 q303 :); let q315 := (q314 + HeckeWeil.Money.scale 2 q304 :); have q316 := (HeckeWeil.Money.payLeft _ _ _ q315 _ (@HeckeWeil.Money.payRight 4 _ _ q313 q248
       (@HeckeWeil.Money.payLeaf 0 4 q248)) :); let q319 := (HeckeWeil.Money.scale 2 q67 :); let q320 := (q318 + (q319 + q310) :); have q321 := (HeckeWeil.Money.payRight _ _ _ q319 _ (HeckeWeil.Money.payLeaf 4 4 q106) :);
       have q323 := (HeckeWeil.Money.payLeft _ _ _ (q313 + q322 + q315) _ (HeckeWeil.Money.payRight _ _ _ q318 _ q321) :); let q325 := (q318 + (q319 + q324) :); have q326 := (HeckeWeil.Money.payRight _ _ _ q325 _
       (@HeckeWeil.Money.payLeft 4 _ _ q315 q20 (@HeckeWeil.Money.payLeft 4 q313 _ q322 q20 (@HeckeWeil.Money.payLeaf 4 4 q20))) :); have q330 := (HeckeWeil.Money.payRight _ _ _ q329 _ (@HeckeWeil.Money.payRight 2 _ _ q314 q304
       (@HeckeWeil.Money.payLeaf 0 2 q304)) :); let q331 := (HeckeWeil.Money.scale 0 q304 :); let q332 := (q314 + q331 :); have q333 := (HeckeWeil.Money.payLeft _ _ _ (q329 + q332) _ (@HeckeWeil.Money.payRight 2 _ _ q318 q67
       (@HeckeWeil.Money.payLeft 2 q319 _ q324 q67 (@HeckeWeil.Money.payLeaf 2 2 q67))) :); let q334 := (HeckeWeil.Money.scale 4 q67 + q324 :); have q335 := (HeckeWeil.Money.payRight _ _ _ (q318 + q334) _
       (@HeckeWeil.Money.payRight 2 q332 _ q329 q303 (@HeckeWeil.Money.payLeft 2 q314 _ q331 q303 (@HeckeWeil.Money.payLeaf 2 2 q303))) :); let q337 := (q329 + (HeckeWeil.Money.scale 4 q303 + q331) :);
       have q338 := (HeckeWeil.Money.payLeft _ _ _ q337 _ (@HeckeWeil.Money.payLeft 2 _ q318 q334 R (@HeckeWeil.Money.payRight 2 _ _ q317 R (@HeckeWeil.Money.payLeaf 0 2 R))) :); have q340 := (HeckeWeil.Money.payLeft _ _ _ q337 _
       (HeckeWeil.Money.payLeft _ _ _ q334 _ q339) :); let q341 := (HeckeWeil.Money.scale 4 q306 + HeckeWeil.Money.scale 0 R + q334 :); have q342 := (HeckeWeil.Money.payRight _ _ _ q341 _ (@HeckeWeil.Money.payRight 2 q332 _ q329 q303
       (@HeckeWeil.Money.payLeft 2 q314 _ q331 q303 (@HeckeWeil.Money.payLeaf 2 2 q303))) :); have q343 := (HeckeWeil.Money.payRight _ _ _ q341 _ (@HeckeWeil.Money.payLeft 2 q329 _ q332 q248 (@HeckeWeil.Money.payRight 2 q322 _ q328 q248
       (@HeckeWeil.Money.payLeaf 0 2 q248))) :); have q348 := (HeckeWeil.Money.payRight _ _ _ q347 _ (@HeckeWeil.Money.payRight 2 q331 _ q314 q304 (@HeckeWeil.Money.payLeaf 0 2 q304)) :); let q350 := (q349 + q334 :);
       let q352 := (HeckeWeil.Money.scale 4 q67 + q310 :); let q353 := (q347 + q315 :); have q354 := (HeckeWeil.Money.payScale 1 4 (q349 + q352 + q353) (q350 + q353) q106 (@HeckeWeil.Money.payLeft 4 _ q350 _ q106
       (@HeckeWeil.Money.payRight 4 _ q334 q349 q106 (@HeckeWeil.Money.payRight 4 q310 q324 _ q106 (HeckeWeil.Money.payLeaf 4 4 q106)))) :); have q355 := (HeckeWeil.Money.payLeft _ _ _ q353 _ (@HeckeWeil.Money.payLeft 1 q349 _ q352 R
       (@HeckeWeil.Money.payRight 1 _ _ q317 R (@HeckeWeil.Money.payLeaf 0 1 R))) :); let q357 := (q317 + HeckeWeil.Money.scale 1 R + q352 :); have q358 := (HeckeWeil.Money.payRight _ _ _ q357 _ (@HeckeWeil.Money.payLeft 4 _ q347 q315 q20
       (@HeckeWeil.Money.payLeft 4 q313 q328 q346 q20 (@HeckeWeil.Money.payLeaf 4 4 q20))) :); let q359 := (q313 + q346 + q315 :); have q360 := (HeckeWeil.Money.payScale 1 4 (q357 + q359) (q357 + q353) q20 q358 :);
       have q361 := (HeckeWeil.Money.payLeft _ _ _ q359 _ (@HeckeWeil.Money.payLeft 1 _ q318 q352 R (@HeckeWeil.Money.payRight 1 _ _ q317 R (@HeckeWeil.Money.payLeaf 1 1 R))) :); have q362 := (HeckeWeil.Money.payLeft _ _ _ q359 _
       (@HeckeWeil.Money.payRight 2 _ q352 q318 q67 (@HeckeWeil.Money.payLeft 2 q319 _ q310 q67 (@HeckeWeil.Money.payLeaf 2 2 q67))) :); have q363 := (HeckeWeil.Money.payRight _ _ _ q320 _ (@HeckeWeil.Money.payLeft 2 _ _ q315 q248
       (@HeckeWeil.Money.payRight 2 q346 _ q313 q248 (@HeckeWeil.Money.payLeaf 2 2 q248))) :); have q367 := (fun (q299 : q248 = q248) (q300 : q304 = q304) (q305 : R < q306) (q307 : q303 ≤ q248) (q308 : q306 ≤ q304) (q309 : q310 < R)
       (q311 : q67 ≤ q248) => have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q320 _ q316) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q323 q326) (HeckeWeil.Money.weakenEq _ _ q299) :);
       have q336 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q325 _ q330) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q333 q335) (HeckeWeil.Money.weakenEq _ _ q300) :); have q344 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q338 q340 q305) (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q343 q307) :); have q345 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q327 q336) q344 :);
       have q351 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q341 _ q306 (HeckeWeil.Money.payLeft _ _ _ q334 _ q339)) (HeckeWeil.Money.payRight _ _ _ q350 _ q348) q308 :);
       have q356 := (HeckeWeil.Money.stepLT _ _ _ q351 (HeckeWeil.Money.payLt _ _ _ _ _ _ q354 q355 q309) :); have q366 := (fun (q312 : q313 < R) => have q364 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q360 q361 q312) (HeckeWeil.Money.payLe _ _ _ _ _ _ q362 q363 q311) :); have q365 := (HeckeWeil.Money.stepTT _ _ _ q345 (HeckeWeil.Money.stepTT _ _ _ q356 q364) :);
       (HeckeWeil.Money.crash _ q365 :) :); (HeckeWeil.Money.refuteLt _ _ q366 :) :); have q368 := (HeckeWeil.Money.Translate.r_le _ q101 _ _ (HeckeWeil.Money.NormLemma.rr q303) q98 :); have q370 := (@congrArg _ Prop _ _ (fun _a => _a q3)
       (@Function.invFun_eq _ _ q301 _ _ q369) :); have q371 := (Eq.mpr (id q370) (LE.le.trans q4 (byContradiction q285)) :);
       have q372 := (@dist_triangle_right Pt NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace q1.val q302 q3.val :); have q506 := (HeckeWeil.Money.protectCut _ q505 (HeckeWeil.Money.protectCut _ q65 q292) :);
       have q507 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 15 0 q14) q506 :); have q508 := (HeckeWeil.Money.protectCut _ q464 q500 (HeckeWeil.Money.DB.mulLogP _ _ q507)
       (HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (Real.log_inv q104) (Real.log_inv R) :); let q522 := (HeckeWeil.Money.scale 125000 q303 :);
       let q523 := (q522 + HeckeWeil.Money.scale 125000 q304 :); let q524 := (q255 + q523 :); have q525 := (HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payRight 250000 _ q245 q246 q20 (@HeckeWeil.Money.payLeaf 0 250000 q20)) :);
       let q528 := (HeckeWeil.Money.scale 125000 q67 :); let q530 := (q527 + (q528 + q529) :); let q532 := (q530 + (q246 + q531 + q524) :); have q534 := (HeckeWeil.Money.payScale 1 250000 q532 (q530 + (q533 + q524)) q20
       (HeckeWeil.Money.payRight _ _ _ q530 _ q525) :); have q535 := (HeckeWeil.Money.payRight _ _ _ q530 _ (@HeckeWeil.Money.payLeft 1 _ _ q524 q19 (@HeckeWeil.Money.payLeft 1 q246 _ q531 q19 (@HeckeWeil.Money.payLeaf 1 1 q19))) :);
       have q538 := (HeckeWeil.Money.payScale 1 1 q532 (q530 + (q537 + q524)) q19 q535 :); have q540 := (HeckeWeil.Money.payRight _ _ _ q530 _ (@HeckeWeil.Money.payRight 250000 _ q524 q537 q248
       (@HeckeWeil.Money.payLeft 250000 q322 q255 q523 q248 (@HeckeWeil.Money.payLeaf 0 250000 q248))) :); have q541 := (HeckeWeil.Money.payRight _ _ _ q528 _ (HeckeWeil.Money.payLeaf 500000 250000 q106) :); let q542 := (q322 + q523 :);
       have q543 := (HeckeWeil.Money.payLeft _ _ _ (q537 + q542) _ (HeckeWeil.Money.payRight _ _ _ q527 _ q541) :); have q546 := (HeckeWeil.Money.payLeft 250000 q537 q545 q542 q20 q544 :); let q548 := (q527 + (q528 + q547) :);
       have q549 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q543 (HeckeWeil.Money.payRight _ _ _ q548 _ q546) :); have q551 := (HeckeWeil.Money.payRight _ _ _ q545 _ (@HeckeWeil.Money.payRight 125000 _ q523 q322 q304
       (@HeckeWeil.Money.payRight 125000 q331 _ q522 q304 (@HeckeWeil.Money.payLeaf 0 125000 q304))) :); let q552 := (q522 + q331 :); have q553 := (HeckeWeil.Money.payLeft _ _ _ (q545 + (q322 + q552)) _
       (@HeckeWeil.Money.payRight 125000 _ _ q527 q67 (@HeckeWeil.Money.payLeft 125000 q528 _ q547 q67 (@HeckeWeil.Money.payLeaf 125000 125000 q67))) :); have q554 := (HeckeWeil.Money.payRight _ _ _ q545 _
       (@HeckeWeil.Money.payRight 125000 q552 _ q322 q303 (@HeckeWeil.Money.payLeft 125000 q522 _ q331 q303 (@HeckeWeil.Money.payLeaf 125000 125000 q303))) :); let q555 := (HeckeWeil.Money.scale 250000 q67 :); let q556 := (q555 + q547 :);
       have q557 := (HeckeWeil.Money.payRight _ _ _ (q527 + q556) _ q554 :); let q559 := (q545 + (q322 + (HeckeWeil.Money.scale 250000 q303 + q331)) :); have q560 := (HeckeWeil.Money.payLeft _ _ _ q559 _
       (@HeckeWeil.Money.payLeft 125000 _ q527 q556 R (@HeckeWeil.Money.payRight 125000 _ _ q526 R (@HeckeWeil.Money.payLeaf 0 125000 R))) :); have q562 := (HeckeWeil.Money.payLeft _ _ _ q559 _
       (HeckeWeil.Money.payLeft _ _ _ q556 _ q561) :); have q563 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 250000 q306 + HeckeWeil.Money.scale 0 R + q556) _ (@HeckeWeil.Money.payRight 125000 _ _ q545 q248
       (@HeckeWeil.Money.payLeft 125000 q322 _ q552 q248 (@HeckeWeil.Money.payLeaf 0 125000 q248))) :); have q568 := (HeckeWeil.Money.payRight _ _ _ q567 _ (@HeckeWeil.Money.payRight 125000 q331 _ q522 q304
       (@HeckeWeil.Money.payLeaf 0 125000 q304)) :); have q570 := (HeckeWeil.Money.payRight _ _ _ (q569 + q556) _ (HeckeWeil.Money.payRight _ _ _ q545 _ q568) :); let q572 := (q567 + q523 :); let q573 := (q545 + q572 :);
       have q574 := (HeckeWeil.Money.payLeft _ _ _ q573 _ (@HeckeWeil.Money.payRight 250000 q556 _ q569 q106 (@HeckeWeil.Money.payRight 250000 q547 _ q555 q106 (@HeckeWeil.Money.payLeaf 750000 250000 q106))) :);
       have q576 := (HeckeWeil.Money.payLeft _ _ _ q573 _ (@HeckeWeil.Money.payRight 500000 _ _ q569 q106 (@HeckeWeil.Money.payRight 500000 q529 _ q555 q106 (@HeckeWeil.Money.payLeaf 500000 500000 q106))) :); let q577 := (q555 + q529 :);
       have q579 := (HeckeWeil.Money.payScale 125000 4 (q569 + q577 + q573) (q569 + (q555 + q578) + q573) q106 q576 :); have q581 := (HeckeWeil.Money.payLeft _ _ _ q573 _ (HeckeWeil.Money.payLeft _ _ _ q577 _ q580) :);
       have q583 := (HeckeWeil.Money.payRight _ _ _ (q527 + q577) _ (HeckeWeil.Money.payLeft _ _ _ q572 _ q582) :); have q585 := (HeckeWeil.Money.payLeft _ _ _ (q533 + q572) _ (@HeckeWeil.Money.payRight 125000 _ q577 q527 q67
       (@HeckeWeil.Money.payLeft 125000 q528 q555 q529 q67 (@HeckeWeil.Money.payLeaf 125000 125000 q67))) :); have q586 := (HeckeWeil.Money.payLeft _ _ _ q523 _ (HeckeWeil.Money.payLeaf 125000 125000 q248) :);
       have q587 := (HeckeWeil.Money.payRight _ _ _ q530 _ (HeckeWeil.Money.payRight _ _ _ q533 _ q586) :); have q593 := (fun (q512 : q245 = q246) (q513 : q248 = q248) (q514 : q304 = q304) (q515 : R < q306) (q516 : q303 ≤ q248)
       (q517 : q306 ≤ q304) (q518 : 0 < q106) (q519 : q310 < R) (q520 : q67 ≤ q248) => have q539 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q534 q538 (HeckeWeil.Money.weakenEq _ _ q512) :);
       have q550 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q540 q549 (HeckeWeil.Money.weakenEq _ _ q513) :); have q558 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q548 _ q551)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q553 q557) (HeckeWeil.Money.weakenEq _ _ q514) :); have q564 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 125000 _ q559 _ q303 q554) q563 q516 :);
       have q565 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q560 q562 q515) q564 :); have q566 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q539 q550) (HeckeWeil.Money.stepLT _ _ _ q558 q565) :);
       have q571 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 125000 _ _ _ q306 (HeckeWeil.Money.payLeft _ _ _ q556 _ q561)) q570 q517 :); have q575 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 250000 _) q574 q518 :); have q592 := (fun (q521 : q19 ≤ 0) => have q584 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q583 (@HeckeWeil.Money.payZero 1 _) q521 :); have q588 := (HeckeWeil.Money.stepLL _ _ _ q584
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q585 q587 q520) :); have q589 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q579 q581 q519) q588 :); have q590 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ q571 q575) q589 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q566 q590) :) :); (HeckeWeil.Money.refuteLe _ _ q592 :) :); have q594 := (HeckeWeil.Money.DB.Same.pos
       (HeckeWeil.Money.DB.invSame q104) q507 :); have q645 := (HeckeWeil.Money.protectCut _ q644 (HeckeWeil.Money.NormLemma.rr q248) (HeckeWeil.Money.DB.mulScale 0 999999 q77) (HeckeWeil.Money.NormLemma.rr q602)
       (HeckeWeil.Money.Translate.yes _ _ q291 (hr j)) (HeckeWeil.Money.DB.mulPP _ _ he hR) q594 :); have q651 := (fun (q7 : ¬dist q1.val (label q1).val ≤ R) => have q509 := (HeckeWeil.Money.protectCut _ q367
       (HeckeWeil.Money.NormLemma.rr q248) (HeckeWeil.Money.NormLemma.rr q304) (HeckeWeil.Money.refuteLe _ _ q7) (HeckeWeil.Money.Translate.yes _ _ q368 q371) q372 (HeckeWeil.Money.protectCut _ q379 q508 hR) q286 :);
       have q510 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right R) _ q313 _ (@HeckeWeil.Money.Bridge.dyadic _ q20 _ (@HeckeWeil.Money.Bridge.right q20) 2) hR q509 :); have q511 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 1 _ q51 _ _ (@HeckeWeil.Money.payRight 1 _ q36 _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (HeckeWeil.Money.payLeaf 1 1 (Real.log R))))) q298 q510 :); have q595 := (HeckeWeil.Money.protectCut _ q593
       (HeckeWeil.Money.DB.mulScale 0 249999 q19) (HeckeWeil.Money.NormLemma.rr q248) (HeckeWeil.Money.NormLemma.rr q304) (HeckeWeil.Money.refuteLe _ _ q7) (HeckeWeil.Money.Translate.yes _ _ q368 q371) q372 q594
       (HeckeWeil.Money.protectCut _ q379 q508 hR) q286 :); have q596 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 249999 q19) q595 :); have q646 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
       (HeckeWeil.Money.Bridge.right q20) _ _ _ (HeckeWeil.Money.Bridge.right q26) q596 q645 :); have q647 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q297 _ q295) (@HeckeWeil.Money.payRight 1 _ _ q297 q27
       (@HeckeWeil.Money.payRight 1 _ q28 _ q27 (HeckeWeil.Money.payRight _ _ _ q25 _ q34))) q646 :); have q649 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q294 q511) (HeckeWeil.Money.stepTL _ _ _ q647 q648) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q58 q649) :) :); (byContradiction q651 :) :); (@Exists.casesOn _ _ (fun x => dist q1.val (label q1).val ≤ R) (@grid_cover _ q2 q1.val) q652 :))
  · intro i hi t hd
    apply congrArg (Function.invFun code)
    funext a
    have : b < |dist (p i).val a.val - r j| :=
      lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,a,h⟩))
    apply propext
    unfold code
    (set_option backward.isDefEq.respectTransparency false in
     let q3 := dist (p i).val a.val
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 126)
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q7 := 1 / (16 * Nat.cast ⌈1 / R⌉₊) + Nat.cast j.val * (4 * buffer ε R)
     let q8 := -q7
     let q9 := q3 + q8
     let q10 := |q9|
     let q11 := HeckeWeil.Money.scale 1 q10
     let q12 := dist (p i).val t.val
     let q13 := HeckeWeil.Money.scale 1 q12
     let q14 := q11 + q13
     let q15 := dist t.val a.val
     let q16 := -q15
     let q17 := q3 + q16
     let q18 := HeckeWeil.Money.scale 1 q17
     let q19 := |q17|
     let q20 := HeckeWeil.Money.scale 1 q19
     let q21 := q18 + q20
     let q22 := HeckeWeil.Money.scale 1 q16 + q21
     let q23 := HeckeWeil.Money.scale 1 q9 + q14 + q22
     let q24 := HeckeWeil.Money.scale 1 (buffer ε R)
     let q25 := HeckeWeil.Money.scale 1 q3
     let q26 := HeckeWeil.Money.scale 1 q8
     let q27 := q25 + q26
     let q28 := q24 + q27
     let q29 := HeckeWeil.Money.scale 1 q15
     have q30 := HeckeWeil.Money.payRight _ _ _ q29 _ (HeckeWeil.Money.payLeaf 1 1 q7)
     have q31 := HeckeWeil.Money.payLeft _ _ _ q23 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q30)
     let q32 := HeckeWeil.Money.scale 2 q7
     let q33 := q29 + q32
     have q34 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payRight 1 q27 _ q24 q8 (@HeckeWeil.Money.payRight 1 q26 _ q25 q8 (@HeckeWeil.Money.payLeaf 1 1 q8)))
     have q35 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q8)
     have q36 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q31) (HeckeWeil.Money.payLeft _ _ _ q23 _ q34) q35
     have q37 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payRight 1 _ q27 q24 q3 (@HeckeWeil.Money.payLeft 1 _ q25 q26 q3 (@HeckeWeil.Money.payLeaf 0 1 q3)))
     have q38 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q37) (HeckeWeil.Money.payLeft _ _ _ q23 _ q34)
     let q39 := q24 + (HeckeWeil.Money.scale 0 q3 + q26)
     let q40 := q33 + q39
     have q41 := HeckeWeil.Money.payRight _ _ _ q40 _ (@HeckeWeil.Money.payLeft 1 _ _ q22 q9 (@HeckeWeil.Money.payLeft 1 _ _ q14 q9 (@HeckeWeil.Money.payLeaf 1 1 q9)))
     have q42 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q9)
     have q43 := HeckeWeil.Money.stepLL _ _ _ q36 (HeckeWeil.Money.payLe _ _ _ _ _ _ q38 q41 q42)
     let q44 := HeckeWeil.Money.scale 2 q9
     let q45 := q44 + q14
     have q46 := HeckeWeil.Money.payRight _ _ _ q45 _ (@HeckeWeil.Money.payLeft 1 _ _ q21 q16 (@HeckeWeil.Money.payLeaf 0 1 q16))
     let q47 := HeckeWeil.Money.scale 0 q16 + q21
     have q48 := HeckeWeil.Money.payLeft _ _ _ (q45 + q47) _ (@HeckeWeil.Money.payLeft 1 _ q33 q39 q15 (@HeckeWeil.Money.payLeft 1 _ q29 q32 q15 (@HeckeWeil.Money.payLeaf 0 1 q15)))
     have q49 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q16)
     have q50 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q40 _ q46) (HeckeWeil.Money.payNeg _ _ _ _ q48) q49
     have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q16) _ (@HeckeWeil.Money.payLeft 1 _ q18 q20 q17 (@HeckeWeil.Money.payLeaf 0 1 q17))
     let q52 := HeckeWeil.Money.scale 0 q15 + q32
     have q53 := HeckeWeil.Money.payRight _ _ _ (q52 + q39) _ (HeckeWeil.Money.payRight _ _ _ q45 _ q51)
     have q54 := HeckeWeil.Money.payRight _ _ _ q52 _ (@HeckeWeil.Money.payRight 1 _ q27 q24 q3 (@HeckeWeil.Money.payLeft 1 _ q25 q26 q3 (@HeckeWeil.Money.payLeaf 0 1 q3)))
     let q55 := HeckeWeil.Money.scale 0 q16 + (HeckeWeil.Money.scale 0 q17 + q20)
     let q56 := q52 + q28
     have q57 := HeckeWeil.Money.payRight _ _ _ q56 _ (@HeckeWeil.Money.payRight 1 q55 _ q45 q16 (@HeckeWeil.Money.payLeft 1 _ _ _ q16 (@HeckeWeil.Money.payLeaf 0 1 q16)))
     have q58 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ (q45 + q55) _ q54) q57
     have q59 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q17)
     have q60 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q16) _ (@HeckeWeil.Money.payLeft 1 _ q18 q20 q17 (@HeckeWeil.Money.payLeaf 0 1 q17))
     have q61 := HeckeWeil.Money.payRight _ _ _ q56 _ (HeckeWeil.Money.payRight _ _ _ q45 _ q60)
     have q62 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q16) _ (@HeckeWeil.Money.payRight 1 q20 _ q18 q19 (@HeckeWeil.Money.payLeaf 1 1 q19))
     have q63 := HeckeWeil.Money.payRight _ _ _ q56 _ (HeckeWeil.Money.payRight _ _ _ q45 _ q62)
     have q64 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q61) q63 (HeckeWeil.Money.DB.absB q17)
     have q65 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q58 q59) q64
     have q66 := HeckeWeil.Money.stepLL _ _ _ q43 (HeckeWeil.Money.stepLL _ _ _ q50 q65)
     let q67 := HeckeWeil.Money.scale 1 q16 + (q18 + HeckeWeil.Money.scale 2 q19)
     let q68 := q45 + q67
     let q69 := HeckeWeil.Money.scale 1 q7
     have q70 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payLeaf 0 1 q15)
     have q71 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q70)
     have q73 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeaf 0 1 (buffer ε R))
     let q74 := q29 + q69
     have q75 := HeckeWeil.Money.payLeft _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q73)
     have q76 := HeckeWeil.Money.payLeft _ _ _ q67 _ (@HeckeWeil.Money.payRight 1 q14 _ q44 q10 (@HeckeWeil.Money.payLeft 1 q11 _ q13 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
     let q77 := HeckeWeil.Money.scale 0 (buffer ε R)
     let q78 := q74 + (q77 + q27)
     have q79 := HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_lt _ _ _ q10 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.co abs _ q9 (@HeckeWeil.Money.Translate.rsub q3 q7))) this
     have q80 := HeckeWeil.Money.payLt _ _ _ _ _ _ q75 (HeckeWeil.Money.payRight _ _ _ q78 _ q76) q79
     let q81 := HeckeWeil.Money.scale 2 q10
     have q82 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeaf 0 1 q12)
     have q83 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q82)
     have q84 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q78 _ q83) (@HeckeWeil.Money.payLeft 1 q78 _ _ _ (HeckeWeil.Money.payRight _ _ _ q74 _ q73)) hd
     have q85 := @abs_dist_sub_le Pt NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace ((p i).val) t.val a.val
     have q86 := HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q12 q19 q12 (@HeckeWeil.Money.NormLemma.co abs _ q17 (@HeckeWeil.Money.Translate.rsub q3 q15)) (@HeckeWeil.Money.NormLemma.rr q12)) q85
     let q87 := q74 + q28
     let q88 := q81 + HeckeWeil.Money.scale 0 q12
     let q89 := q44 + q88
     have q90 := HeckeWeil.Money.payRight _ _ _ q87 _ (HeckeWeil.Money.payRight _ _ _ q89 _ q62)
     have q91 := HeckeWeil.Money.payRight _ _ _ q87 _ (@HeckeWeil.Money.payLeft 1 q89 _ q22 q12 (HeckeWeil.Money.payRight _ _ _ q44 _ q82))
     have q92 := HeckeWeil.Money.payLeft _ _ _ q22 _ (@HeckeWeil.Money.payRight 1 q14 _ q44 q10 (@HeckeWeil.Money.payLeft 1 q11 q81 q13 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
     have q93 := HeckeWeil.Money.payRight _ _ _ q87 _ (@HeckeWeil.Money.payLeft 1 _ q45 q22 q9 (@HeckeWeil.Money.payLeft 1 _ q44 q14 q9 (@HeckeWeil.Money.payLeaf 1 1 q9)))
     let q105 := HeckeWeil.Money.scale 2 q3
     have q106 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payLeaf 0 1 q8)
     have q107 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q106)
     have q109 := HeckeWeil.Money.payRight _ _ _ (q74 + (q24 + (q105 + HeckeWeil.Money.scale 0 q8))) _ (@HeckeWeil.Money.payLeft 1 _ _ q22 q9 (@HeckeWeil.Money.payLeft 1 _ _ q14 q9 (@HeckeWeil.Money.payLeaf 0 1 q9)))
     have q110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q8) _ (HeckeWeil.Money.payLeaf 2 1 q3)
     have q111 := HeckeWeil.Money.payRight _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q110)
     let q112 := HeckeWeil.Money.scale 0 q9
     let q113 := q112 + q14
     let q114 := q113 + q22
     have q115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 q3) _ (HeckeWeil.Money.payLeaf 0 1 q8)
     have q116 := HeckeWeil.Money.payRight _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q115)
     have q117 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q111) (HeckeWeil.Money.payLeft _ _ _ q114 _ q116)
     have q119 := HeckeWeil.Money.payRight _ _ _ q113 _ (@HeckeWeil.Money.payLeft 1 _ _ q21 q16 (@HeckeWeil.Money.payLeaf 0 1 q16))
     let q120 := q24 + (HeckeWeil.Money.scale 3 q3 + q26)
     have q121 := HeckeWeil.Money.payRight _ _ _ (q74 + q120) _ q119
     let q123 := HeckeWeil.Money.scale 0 q15 + q69
     have q124 := HeckeWeil.Money.payRight _ _ _ q123 _ (@HeckeWeil.Money.payRight 1 _ _ q24 q3 (@HeckeWeil.Money.payLeft 1 _ _ q26 q3 (@HeckeWeil.Money.payLeaf 3 1 q3)))
     have q125 := HeckeWeil.Money.payLeft _ _ _ (q113 + q55) _ q124
     let q126 := HeckeWeil.Money.scale 4 q3 + q26
     let q127 := q123 + (q24 + q126)
     have q128 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payRight 1 q55 _ q113 q16 (@HeckeWeil.Money.payLeft 1 _ _ _ q16 (@HeckeWeil.Money.payLeaf 0 1 q16)))
     let q133 := q113 + q67
     have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q15) _ (HeckeWeil.Money.payLeaf 0 1 q7)
     have q135 := HeckeWeil.Money.payLeft _ _ _ (q24 + q126) _ q134
     have q137 := HeckeWeil.Money.payLeft _ _ _ q67 _ (@HeckeWeil.Money.payRight 1 q14 _ q112 q10 (@HeckeWeil.Money.payLeft 1 q11 q81 q13 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
     let q138 := HeckeWeil.Money.scale 0 q7
     let q139 := q29 + q138
     have q140 := HeckeWeil.Money.payRight _ _ _ (q139 + (q77 + q126)) _ q137
     have q142 := HeckeWeil.Money.payRight _ _ _ q139 _ (@HeckeWeil.Money.payRight 2 _ q126 q77 q3 (@HeckeWeil.Money.payLeft 2 q105 _ q26 q3 (@HeckeWeil.Money.payLeaf 2 2 q3)))
     let q143 := q112 + (q81 + q13) + q67
     have q144 := HeckeWeil.Money.payRight _ _ _ q29 _ (HeckeWeil.Money.payLeaf 0 2 q7)
     let q145 := q105 + q26
     have q146 := HeckeWeil.Money.payLeft _ _ _ (q77 + q145) _ q144
     let q150 := q33 + (q24 + q145)
     let q151 := q112 + q88
     have q152 := HeckeWeil.Money.payRight _ _ _ q150 _ (HeckeWeil.Money.payRight _ _ _ q151 _ q62)
     have q153 := HeckeWeil.Money.payRight _ _ _ q150 _ (@HeckeWeil.Money.payLeft 1 q151 _ q22 q12 (@HeckeWeil.Money.payRight 1 q88 _ q112 q12 q82))
     have q154 := HeckeWeil.Money.payLeft _ _ _ q22 _ (@HeckeWeil.Money.payRight 1 q14 _ q112 q10 (@HeckeWeil.Money.payLeft 1 q11 q81 q13 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
     have q155 := HeckeWeil.Money.payRight _ _ _ q150 _ (@HeckeWeil.Money.payLeft 1 q113 _ q22 q9 (@HeckeWeil.Money.payLeft 1 q112 _ q14 q9 (@HeckeWeil.Money.payLeaf 0 1 q9)))
     have q162 := fun (q94 : q19 ≤ q12) (q95 : q12 ≤ buffer ε R) (q96 : q3 ≤ q7) (q97 : buffer ε R < q10) (q98 : q7 < q15) (q99 : -q17 ≤ q19) (q100 : q17 = q17) (q101 : q16 = q16) (q102 : q9 = q9) (q103 : q8 = q8) =>
       have q108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q107) (@HeckeWeil.Money.payNeg 1 _ _ q7 (@HeckeWeil.Money.payLeft 1 _ _ q23 q7 (@HeckeWeil.Money.payLeft 1 q74 q33 _ q7 q30)))
       (HeckeWeil.Money.weakenEq _ _ q103) :); have q118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q109 q117 (HeckeWeil.Money.weakenEq _ _ q102) :); have q122 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q121 (@HeckeWeil.Money.payNeg 1 _ _ q15
       (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeft 1 _ q74 q120 q15 q70))) (HeckeWeil.Money.weakenEq _ _ q101) :); have q129 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q17
       (@HeckeWeil.Money.payRight 1 q55 q47 q113 q17 q51)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q125 q128) (HeckeWeil.Money.weakenEq _ _ q100) :); have q130 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 1 _ _ q17
       (@HeckeWeil.Money.payRight 1 _ q114 q127 q17 (@HeckeWeil.Money.payRight 1 _ q22 q113 q17 q60))) (@HeckeWeil.Money.payRight 1 q114 _ q127 q19 (@HeckeWeil.Money.payRight 1 q22 q67 q113 q19 q62)) q99 :);
       have q131 := (HeckeWeil.Money.stepLL _ _ _ q122 (HeckeWeil.Money.stepLL _ _ _ q129 q130) :); have q132 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q108 q118) q131 :); have q136 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q133 _ q135) (@HeckeWeil.Money.payLeft 1 _ _ q133 q15 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeft 1 _ q29 _ q15 (HeckeWeil.Money.payLeaf 0 1 q15)))) q98 :);
       have q141 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q133 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 q77 q24 q126 _ (HeckeWeil.Money.payLeaf 0 1 (buffer ε R))))) q140 q97 :);
       have q147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q143 _ q142) (HeckeWeil.Money.payLeft _ _ _ q143 _ q146) q96 :); have q148 := (HeckeWeil.Money.stepTT _ _ _ q136
       (HeckeWeil.Money.stepTL _ _ _ q141 q147) :); have q149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q143 _ q12 (@HeckeWeil.Money.payLeft 1 _ _ q67 q12 (@HeckeWeil.Money.payRight 1 q88 _ q112 q12 q82)))
       (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q33 _ (@HeckeWeil.Money.payLeft 1 q77 q24 q145 _ (HeckeWeil.Money.payLeaf 0 1 (buffer ε R))))) q95 :); have q161 := (fun (q104 : 0 ≤ q9) =>
       have q156 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.absPos _ q104) :); have q157 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q150 _ q154) q155 q156 :); have q158 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q152 q153 q94) q157 :); have q159 := (HeckeWeil.Money.stepTL _ _ _ q148 (HeckeWeil.Money.stepLL _ _ _ q149 q158) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q132 q159) :) :);
       (HeckeWeil.Money.refuteLe _ _ q161 :)
     have q170 := fun (q1 : dist (p i).val a.val ≤ r j) => have q169 := (fun (q2 : ¬dist t.val a.val ≤ r j) => have q72 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q56 _ q7 (@HeckeWeil.Money.payLeft 1 _ q52 q28 q7
       (@HeckeWeil.Money.payRight 1 _ q32 _ q7 (HeckeWeil.Money.payLeaf 1 1 q7)))) q71 (HeckeWeil.Money.refuteLe _ _ q2) :); have q163 := (HeckeWeil.Money.protectCut _ q162 q86 hd q1 q79 (HeckeWeil.Money.refuteLe _ _ q2)
       (HeckeWeil.Money.DB.absB q17) (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.NormLemma.rr q16) (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.rr q8) :); have q164 := (HeckeWeil.Money.DB.absNeg _
       (HeckeWeil.Money.relax _ _ q163) :); have q165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q87 _ q92) (HeckeWeil.Money.payNeg _ _ _ _ q93) (HeckeWeil.Money.weakenEq _ _ q164) :);
       have q166 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q90 q91 q86) q165 :); have q167 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q72 q80) (HeckeWeil.Money.stepLL _ _ _ q84 q166) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q66 q167) :) :); (byContradiction q169 :)
     let q173 := q29 + q13
     let q174 := q11 + q173 + q22
     let q175 := q25 + q69
     have q176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q9) _ (HeckeWeil.Money.payLeaf 0 1 q8)
     have q177 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q176)
     have q178 := HeckeWeil.Money.payRight _ _ _ q25 _ (HeckeWeil.Money.payLeaf 0 1 q7)
     have q179 := HeckeWeil.Money.payLeft _ _ _ (q24 + (HeckeWeil.Money.scale 0 q8 + HeckeWeil.Money.scale 1 q9)) _ q178
     have q180 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q179)
     have q181 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q8)
     have q182 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q177) q180 q181
     let q183 := q25 + q138
     have q184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q8) _ (HeckeWeil.Money.payLeaf 0 1 q9)
     have q185 := HeckeWeil.Money.payRight _ _ _ q183 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q184)
     have q186 := HeckeWeil.Money.payLeft _ _ _ q138 _ (HeckeWeil.Money.payLeaf 1 1 q3)
     have q187 := HeckeWeil.Money.payLeft _ _ _ (q24 + (HeckeWeil.Money.scale 0 q8 + q112)) _ q186
     let q188 := q105 + q138
     have q189 := HeckeWeil.Money.payRight _ _ _ q188 _ (@HeckeWeil.Money.payRight 1 _ _ q24 q8 (@HeckeWeil.Money.payLeft 1 _ q26 q112 q8 (HeckeWeil.Money.payLeaf 0 1 q8)))
     have q190 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q187) (HeckeWeil.Money.payLeft _ _ _ q174 _ q189)
     have q191 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q9)
     have q192 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q185) q190 q191
     have q193 := HeckeWeil.Money.payLeft _ _ _ q22 _ (@HeckeWeil.Money.payRight 1 q173 _ q11 q15 (@HeckeWeil.Money.payLeft 1 q29 _ q13 q15 (@HeckeWeil.Money.payLeaf 1 1 q15)))
     let q194 := q26 + q112
     let q195 := q24 + q194
     let q196 := q188 + q195
     have q197 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q196 _ q193)
     let q198 := q11 + (HeckeWeil.Money.scale 2 q15 + q13)
     have q199 := HeckeWeil.Money.payRight _ _ _ q198 _ (@HeckeWeil.Money.payLeft 1 _ _ q21 q16 (@HeckeWeil.Money.payLeaf 1 1 q16))
     have q200 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q16)
     have q201 := HeckeWeil.Money.payLe _ _ _ _ _ _ q197 (HeckeWeil.Money.payRight _ _ _ q196 _ q199) q200
     have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q16) _ (@HeckeWeil.Money.payLeft 1 q18 _ q20 q17 (@HeckeWeil.Money.payLeaf 1 1 q17))
     let q203 := q183 + q195
     have q204 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q202)
     have q205 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q17)
     have q206 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 1 _ _ _ q3 q16 (@HeckeWeil.Money.payLeft 1 _ q196 _ q3 (@HeckeWeil.Money.payLeft 1 q183 q188 q195 q3 q186))
       (HeckeWeil.Money.payRight _ _ _ q196 _ q199)) q204 q205
     have q207 := HeckeWeil.Money.stepLL _ _ _ q206 (@HeckeWeil.Money.payLe 1 _ _ _ q17 q19 q204 (@HeckeWeil.Money.payRight 1 _ _ q203 q19 (@HeckeWeil.Money.payRight 1 q22 q67 q198 q19 q62)) (@HeckeWeil.Money.DB.absA q17))
     have q208 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q182 q192) (HeckeWeil.Money.stepLL _ _ _ q201 q207)
     let q209 := q77 + q194
     let q210 := q183 + q209
     have q211 := HeckeWeil.Money.payRight _ _ _ q210 _ (@HeckeWeil.Money.payLeft 1 q198 _ q67 q10 (@HeckeWeil.Money.payLeft 1 q11 q81 _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
     have q212 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q203 _ _ (@HeckeWeil.Money.payRight 1 _ q195 q183 _ (@HeckeWeil.Money.payLeft 1 q77 q24 q194 _ (HeckeWeil.Money.payLeaf 0 1 (buffer ε R))))) q211 q79
     have q213 := HeckeWeil.Money.payLeft _ _ _ q67 _ (@HeckeWeil.Money.payRight 1 q173 _ q81 q15 (@HeckeWeil.Money.payLeft 1 q29 _ q13 q15 (@HeckeWeil.Money.payLeaf 1 1 q15)))
     have q215 := HeckeWeil.Money.payRight _ _ _ (q175 + q209) _ (@HeckeWeil.Money.payLeft 1 _ _ q67 q12 (@HeckeWeil.Money.payRight 1 _ q173 q81 q12 (@HeckeWeil.Money.payRight 1 _ q13 q29 q12 (HeckeWeil.Money.payLeaf 0 1 q12))))
     have q216 := HeckeWeil.Money.payLe _ _ _ _ _ _ q215 (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 q209 q195 q175 _ (@HeckeWeil.Money.payLeft 1 q77 q24 q194 _ (HeckeWeil.Money.payLeaf 0 1 (buffer ε R))))) hd
     let q217 := q175 + q195
     have q218 := HeckeWeil.Money.payRight _ _ _ q217 _ (@HeckeWeil.Money.payLeft 1 _ _ q22 q12 (@HeckeWeil.Money.payRight 1 _ q173 q81 q12 (@HeckeWeil.Money.payRight 1 _ q13 q29 q12 (HeckeWeil.Money.payLeaf 0 1 q12))))
     have q219 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q19 (@HeckeWeil.Money.payRight 1 q22 q67 _ q19 q62)) q218 q86
     have q220 := HeckeWeil.Money.payRight _ _ _ q217 _ (@HeckeWeil.Money.payLeft 1 _ _ q22 q10 (@HeckeWeil.Money.payLeft 1 q11 q81 q173 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
     have q221 := HeckeWeil.Money.payLeft _ _ _ q174 _ (@HeckeWeil.Money.payRight 1 q195 _ q175 q9 (@HeckeWeil.Money.payRight 1 q194 _ q24 q9 (@HeckeWeil.Money.payRight 1 q112 _ q26 q9 (HeckeWeil.Money.payLeaf 0 1 q9))))
     have q226 := HeckeWeil.Money.payRight _ _ _ q25 _ (HeckeWeil.Money.payLeaf 1 1 q7)
     have q227 := HeckeWeil.Money.payLeft _ _ _ (q26 + HeckeWeil.Money.scale 1 q9) _ q226
     have q228 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q9) _ (HeckeWeil.Money.payLeaf 1 1 q8)
     have q229 := HeckeWeil.Money.payRight _ _ _ (q25 + q32) _ q228
     have q231 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeft 1 _ q25 q32 q3 (@HeckeWeil.Money.payLeaf 0 1 q3))) q229
     have q233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3) _ (HeckeWeil.Money.payLeaf 1 1 q7)
     have q234 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payLeaf 0 1 q3)
     have q239 := fun (q222 : q8 = q8) (q223 : q9 = q9) (q224 : q7 < q3) => have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q227) q229 (HeckeWeil.Money.flipEq _ _ q222) :);
       have q232 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q231 (@HeckeWeil.Money.payRight 1 _ _ _ q9 (@HeckeWeil.Money.payRight 1 _ q44 q26 q9 (@HeckeWeil.Money.payLeaf 1 1 q9))) (HeckeWeil.Money.flipEq _ _ q223) :);
       have q235 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ (q26 + q44) _ q233) (HeckeWeil.Money.payLeft _ _ _ (q26 + q44) _ q234) q224 :); have q238 := (fun (q225 : q9 < 0) =>
       have q236 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q175 q9 (@HeckeWeil.Money.payRight 1 _ q44 q26 q9 (@HeckeWeil.Money.payLeaf 1 1 q9))) (@HeckeWeil.Money.payZero 1 _) q225 :);
       have q237 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q230 q232) (HeckeWeil.Money.stepTT _ _ _ q235 q236) :); (HeckeWeil.Money.crash _ q237 :) :); (HeckeWeil.Money.refuteLt _ _ q238 :)
     have q246 := fun (q171 : dist t.val a.val ≤ r j) => have q214 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q210 _ q213) (@HeckeWeil.Money.payLeft 1 q210 _ _ q7
       (@HeckeWeil.Money.payLeft 1 q183 q175 q209 q7 q178)) q171 :); have q245 := (fun (q172 : ¬dist (p i).val a.val ≤ r j) => have q240 := (HeckeWeil.Money.protectCut _ q239 (HeckeWeil.Money.NormLemma.rr q8)
       (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.refuteLe _ _ q172) :); have q241 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.absPos _ q240) :); have q242 := (HeckeWeil.Money.stepLL _ _ _ q219
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q220 q221 q241) :); have q243 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q212 q214) (HeckeWeil.Money.stepLL _ _ _ q216 q242) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ q208 q243) :) :); (byContradiction q245 :)
     exact Iff.intro q170 q246)

end OAI.NumberTheory.ShaFiniteness.Jets
