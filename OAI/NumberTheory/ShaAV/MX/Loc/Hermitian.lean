-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Size
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.NumberTheory.HeckeWeil.Money

/-!
## Linear forms peaking at individual points

At an archimedean place we may peak at a point of projective space by
pairing with a unit representative. Here we relate the gap off the
peak to the sup-norm chordal function.
-/

public section
noncomputable section
namespace SAV.MX.Loc

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC ComplexConjugate Finset
open scoped InnerProductSpace

variable (X : PV) (e : ℂ ≃+* ℂ)
local notation "w" => World.inf e

private def vec (x : X) : EuclideanSpace ℂ X.ι :=
  WithLp.toLp 2 (fun i => e (X.coord x i))

private def rep (x : X) :=
  ((‖vec X e x‖ : ℂ)⁻¹) • vec X e x

/-- Coefficients of a linear form peaking at x. -/
def peakCoeff (x : X) (i : X.ι) : ℂ :=
  e.symm (conj (rep X e x i))

/-- Linear form on normalized coordinates. -/
@[expose] def peak (x : X) : X → ℂ :=
  ∑ i, peakCoeff X e x i • X.var i

lemma peak_def (x : X) :
    peak X e x = ∑ i, peakCoeff X e x i • X.var i := rfl

private lemma size_le (x : X) : X.size w x ≤ ‖vec X e x‖ :=
  (w).sup_le (norm_nonneg _) fun i => PiLp.norm_apply_le (vec X e x) i

private lemma sq_le (x : X) :
    ‖vec X e x‖ ^ 2 ≤ Fintype.card X.ι * (X.size w x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (X.le_size w x i) _

private lemma pos (x : X) : 0 < ‖vec X e x‖ :=
  (X.size_pos w x).trans_le (size_le ..)

private lemma norm_rep (x : X) : ‖rep X e x‖ = 1 := by
  rw [rep, norm_smul, norm_inv, Complex.norm_real, norm_norm]
  exact inv_mul_cancel₀ (pos X e x).ne'

lemma peakCoeff_le (x : X) (i : X.ι) : (w).v (peakCoeff X e x i) ≤ 1 := by
  rw [World.v_inf, peakCoeff, RingEquiv.apply_symm_apply, Complex.norm_conj]
  exact (PiLp.norm_apply_le _ _).trans (norm_rep ..).le

private lemma peak_eq (x y : X) :
    e (peak X e x y) = ⟪rep X e x, vec X e y⟫_ℂ := by
  simp [peak, peakCoeff, PiLp.inner_apply, vec, mul_comm, PV.var]

private lemma peak_self (x : X) :
    (w).v (peak X e x x) = ‖vec X e x‖ := by
  rw [World.v_inf, peak_eq, rep, inner_smul_left, inner_self_eq_norm_sq_to_K,
    norm_mul, norm_pow]
  simp
  field_simp [(pos X e x).ne']

lemma peak_self_ge (x : X) : X.size w x ≤ (w).v (peak X e x x) :=
  (size_le ..).trans (peak_self ..).ge

lemma peak_ne (x : X) : peak X e x x ≠ 0 :=
  (w).v.pos_iff.mp ((X.size_pos w x).trans_le (peak_self_ge ..))

private lemma wedge_le (x y : X) (a : ℂ) :
    (w).wedge (X.coord x) (X.coord y) ≤ 2 * X.size w x * ‖vec X e y - a • rep X e x‖ := by
  have hx := X.size_pos w x
  apply (w).sup_le (by positivity)
  rintro ⟨i,j⟩
  let z := vec X e y - a • rep X e x
  have h (i j : X.ι) : ‖e (X.coord x i) * z j‖ ≤ X.size w x * ‖z‖ := by
    rw [norm_mul]
    exact mul_le_mul (X.le_size w x i) (PiLp.norm_apply_le _ _) (norm_nonneg _) hx.le
  have heq : e (X.coord x i * X.coord y j - X.coord x j * X.coord y i) =
      e (X.coord x i) * z j - e (X.coord x j) * z i := by
    simp [z, rep, vec]
    ring
  rw [World.v_inf, heq, mul_assoc, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h i j) (h j i))

private lemma resid_sq (x y : X) :
    ‖vec X e y - e (peak X e x y) • rep X e x‖ ^ 2 =
    ‖vec X e y‖ ^ 2 - (w).v (peak X e x y) ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← inner_conj_symm,
    ← peak_eq, Complex.mul_conj', ← Complex.ofReal_pow,
    norm_smul, norm_rep, World.v_inf]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

lemma peak_decay (x y : X) :
    (w).v (peak X e x y) / (w).v (peak X e y y) ≤
      1 - X.chord w x y ^ 2 / (8 * (Fintype.card X.ι + 1)) := by
  rw [peak_self X e y]
  have hw := wedge_le X e x y (e (peak X e x y))
  have hw0 : 0 ≤ (w).wedge (X.coord x) (X.coord y) := (w).sup_nonneg _
  apply le_sub_comm.mp
  calc
    _ ≤ ‖vec X e y - e (peak X e x y) • rep X e x‖ ^ 2 / (2 * ‖vec X e y‖ ^ 2) := by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
       let q2 : ℝ := Nat.cast (Fintype.card X.ι)
       let q3 := q2 + 1
       let q4 := ‖vec X e y - DFunLike.coe e (peak X e x y) • rep X e x‖
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q6 := @congrArg _ Prop _ _ (fun _a => _a ^ 2 / (8 * q3) ≤ q4 ^ 2 / (2 * ‖vec X e y‖ ^ 2) :) (PV.chord.eq_1 X (World.inf e) x y)
       let q8 := World.wedge (World.inf e) (X.coord x) (X.coord y)
       let q9 := PV.size X (World.inf e) x
       let q10 := PV.size X (World.inf e) y
       let q11 := Real.log q4
       let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q11
       let q13 := ‖vec X e y‖ ^ 2
       let q14 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q13
       let q15 := q14⁻¹
       let q16 := q4 ^ 2
       let q17 := Real.log (q15 * q16)
       let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q17
       let q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q3
       let q20 := Real.log q19
       let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q20
       let q22 := q18 + q21
       let q23 := q12 + q22
       let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q3)
       let q25 := q19⁻¹
       let q26 := Real.log q25
       let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q26
       let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + (q24 + q27)
       let q29 := q23 + q28
       let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q13)
       let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q30
       let q32 := Real.log q15
       let q33 := Real.log q16
       let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q33
       let q35 := Real.log q14
       have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q32 + q34) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q35)
       have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q36
       have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q37
       let q39 := q10 * q9
       let q40 := Real.log q39
       let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q40
       let q42 := Real.log q10
       let q43 := Real.log q9
       let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q42 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q43
       let q45 := q41 + q44
       let q46 := q39⁻¹
       let q47 := Real.log q46
       let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q47
       let q49 := q46 * q8
       let q50 := Real.log q49
       let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q50
       let q52 := Real.log q8
       let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q52
       let q54 := q51 + q53
       let q55 := q45 + (q48 + q54)
       let q56 := q49 ^ 2
       let q57 := Real.log q56
       let q58 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q57
       let q59 := q25 * q56
       let q60 := Real.log q59
       let q61 := q4 * q9
       let q62 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log q61)
       let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q60 + q62
       let q64 := q58 + q63
       let q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q61
       let q66 := Real.log q65
       let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q66
       let q68 := q10 ^ 2
       let q69 := Real.log q68
       let q70 := q67 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q69
       let q71 := q68 * q2
       let q72 := Real.log q71
       let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q72
       let q74 := Real.log q2
       let q75 := q73 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q74
       let q76 := q70 + q75
       let q77 := q64 + q76
       let q78 := q55 + q77
       have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q38
       have q80 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q79
       let q81 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q35
       have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q34 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32))
       have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q82
       have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q83
       have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q84
       have q86 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q85 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q32 _ (@Real.log_inv q14))
       let q87 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q32
       let q88 := q31 + (q81 + (q87 + q34))
       have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q23 q28 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q12 q22 q11
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q11)))
       have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q89
       let q91 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
       let q92 := q91 + q22
       let q93 := q92 + q28
       have q94 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q88 + q93 + q78) (q88 + q29 + q78) q11 q90
       have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q81 q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q34 _ q87 q33
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q33)))
       have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q95
       have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q96
       have q98 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 2)
       have q99 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q94 q97 q98
       have q100 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q86 q99
       have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q27 q24 q26
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26))
       have q102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q101
       let q103 := q87 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q33
       let q104 := q81 + q103
       let q105 := q31 + q104
       have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q105 _ q102
       have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q106
       let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26
       let q109 := q24 + q108
       let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + q109
       have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q22 q91 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q21 q18 q20
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q20)))
       have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q105 _ q111
       have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q112
       have q114 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q113
       have q115 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q114 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q26 _ (@Real.log_inv q19))
       have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q77 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q45 q47 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q48 q54 q47
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q47)))
       let q117 := q91 + (q18 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q20)
       let q118 := q117 + q110
       let q119 := q105 + q118
       have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q116
       let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q47
       have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q121 + q54) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q41 q44 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q40))
       have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q77 _ q122
       have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q123
       have q125 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q124
       have q126 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q120 q125 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q47 _ (@Real.log_inv q39))
       let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q40
       let q128 := q127 + q44
       let q129 := q128 + (q121 + q54)
       have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q64 q76 q57 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q58 q63 q57
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q57)))
       have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q130
       have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q128 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q54 _ q121 q50 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q51 _ q53 q50
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q50)))
       let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q57
       let q134 := q133 + q63
       let q135 := q134 + q76
       have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q132
       have q137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q136
       let q138 := q121 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q50 + q53)
       let q139 := q128 + q138
       have q140 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q119 + (q129 + q135)) (q119 + (q139 + q135)) q50 q137
       have q141 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q49 2)
       have q142 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q131 q140 q141
       have q143 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q126 q142
       have q144 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q115 q143
       have q145 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q100 q144
       have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q70 q75 q69 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q67 q69
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q69)))
       have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q146
       have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q147
       have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q44 _ q127 q42 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q42
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q42)))
       let q150 := q134 + (q67 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q69 + q75)
       have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q149
       have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q151
       let q153 := q127 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q42 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q43) + q138 + q150
       let q154 := q119 + q153
       have q155 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q119 + (q139 + q150)) q154 q42 q152
       have q156 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q10 2)
       have q157 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q148 q155 q156
       have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log 1)
       have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q13)) _ q158
       have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q159
       have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q160
       have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q161
       have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q162
       have q164 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
       have q165 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q154) q163 q164
       have q166 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q157 q165
       have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3 _ q31 q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3 _ _ q30 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3 _)))
       have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q167
       let q169 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q30 + q104
       have q170 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 3 (q169 + q118 + q153) q154 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q168
       have q171 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q170 q163
       have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q110 _ q117 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q109 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
       have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q172
       have q174 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q171 q173 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
       have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q43) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q42)
       have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q127 _ q175
       have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ q176
       have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q177
       let q179 := q169 + (q117 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + q109))
       have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q178
       have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q42) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q43)
       have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q127 _ q181
       have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ q182
       have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q183
       have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q184
       have q186 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q180 q185
       have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q42 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q43) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q40)
       have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ q187
       have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q188
       have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q189
       have q191 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (PV.size_pos X (World.inf e) y) (PV.size_pos X (World.inf e) x)
       have q192 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q191
       have q193 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q186 q190 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q192)
       have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))
       let q195 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q3)
       have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q195 + q108) _ q194
       have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q196
       have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q197
       let q199 := q41 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q42 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q43)
       let q200 := q199 + q138
       let q201 := q200 + q150
       have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q198
       have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q195 q24 q108 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))
       have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q203
       have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q204
       have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q205
       have q207 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q202 q206
       let q208 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + (q195 + q108)
       have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q208 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q22 q91 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q21 q18 q20
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q20)))
       have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q209
       have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q210
       have q212 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 7 0 q3
       have q213 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
       have q214 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q213 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
       have q215 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q212 q214
       have q216 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q215
       have q217 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q207 q211 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q216)
       have q218 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q193 q217
       have q219 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q174 q218
       have q220 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q166 q219
       have q221 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q145 q220
       let q222 := q92 + q208
       have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q30) _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q81 q103 q35 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q35))
       have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q223
       have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q224
       have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q226
       let q228 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q35
       let q229 := q228 + q103
       have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q229 _ q227
       have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q230
       have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q231
       have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q13)
       have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ q233
       have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q234
       have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q229 _ q235
       have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q236
       have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q237
       have q239 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q232 q238
       have q240 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q13
       have q241 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 (pos X e y)
       have q242 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q240 q241
       have q243 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q242
       have q244 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q243
       have q245 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q225 q239 q244
       have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q74) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q72)
       have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q67 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q69) _ q246
       have q248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q247
       have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q248
       let q250 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log q13)
       let q251 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q250 + q229
       let q252 := q251 + q222
       have q253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q249
       have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q72 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q74) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q67 q69
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q69))
       have q255 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q254
       have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q255
       have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q256
       have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q72) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q74)
       have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q258
       have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q259
       have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q260
       have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q261
       have q263 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q257 q262
       have q264 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (‖vec X e y‖) 2
       have q265 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q264 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 1))
       have q266 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q10 2
       have q267 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q266 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q68 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q10) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q10 1))
       have q268 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q267
       have q269 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 q68
       have q270 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q268 q269
       have q271 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q265 q270
       have q272 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q271 (sq_le X e y)
       have q273 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q241 q272
       have q274 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q273
       have q275 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q274
       have q276 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q253 q263 q275
       have q277 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q245 q276
       let q278 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q72 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q74
       let q279 := q70 + q278
       have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q63 q133 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q62 q60
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q60)))
       have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q280
       have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q281
       have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26)
       have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ q283
       have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q284
       have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ q285
       let q287 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q60 + q62
       have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q200 + (q133 + q287 + q279)) _ q286
       have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q279 q57 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q133 q58 q287 q57
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q57)))
       let q290 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + (q195 + q27)
       let q291 := q92 + q290
       let q292 := q251 + q291
       have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q289
       have q294 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q288 q293
       have q295 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (‖vec X e y‖) 1
       have q296 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q240 q295
       have q297 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q14) q296
       have q298 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q297 (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q4 1)
       have q299 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q8 q46
       have q300 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ q46 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co _ _ q39 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q9 q10))) q299
       have q301 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q8 _) q300
       have q302 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
       have q303 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q301 q302
       have q304 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q49 1
       have q305 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q303 q304
       have q306 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _) q305
       have q307 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
       have q308 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q307 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
       have q309 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q308
       have q310 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q306 q309
       have q311 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q56 q25
       have q312 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q310 q311
       have q313 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q312
       have q314 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q4 2
       have q315 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q314 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q302) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 1))
       have q316 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q302 q265
       have q317 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q316
       have q318 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q315 q317
       have q319 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q16 q15
       have q320 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q318 q319
       have q321 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q320
       have q322 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q313 q321
       have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q199 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q54 _ q121 q50 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q51 _ q53 q50
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q50)))
       let q330 := q58 + q287
       let q331 := q330 + q279
       have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ q329
       have q333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q332
       have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q199 q47 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q121 q48 q54 q47
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q47)))
       have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q334
       have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q199 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q54 _ q48 q52 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q53 _ q51 q52
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q52)))
       have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ q336
       have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q337
       have q339 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q335 q338
       have q347 := fun (q340 : 0 < q56) (q341 : 0 ≤ q49) => have q345 := (fun (q342 : q49 ≤ 0) => have q343 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 1 q341 q342 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q343 q340 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q345 :)
       have q355 := fun (q348 : 0 < q59) (q349 : 0 ≤ q25) => have q353 := (fun (q350 : q56 ≤ 0) => have q351 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q349 q350 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q351 q348 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q353 :)
       have q356 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
       have q357 := OAI.NumberTheory.HeckeWeil.Money.DB.addNN _ _ q213 q356
       have q358 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q212 q357
       have q359 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q19) q358
       have q361 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (PV.size_pos X (World.inf e) y)
       have q362 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (PV.size_pos X (World.inf e) x)
       have q363 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q361 q362
       have q364 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q39) q363
       have q365 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q364 hw0
       have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q330 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q70 q278 q66 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q67 _ q66
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q66)))
       let q371 := q48 + (q51 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q52)
       let q372 := q199 + q371
       have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q370
       have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q373
       have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ q375
       have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q229 _ q376
       have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _ q377
       let q379 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q66 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q69
       let q380 := q379 + q278
       let q381 := q330 + q380
       let q382 := q372 + q381
       have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q382 _ q378
       have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q380 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q287 _ q58 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q62 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 _)))
       have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q384
       let q386 := OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q250
       let q387 := q386 + q229
       have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q387 + q291) _ q385
       have q389 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q383 q388
       have q397 := fun (q390 : 0 < q49) (q391 : 0 ≤ q46) => have q395 := (fun (q392 : q8 ≤ 0) => have q393 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q391 q392 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q393 q390 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q395 :)
       have q399 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q302 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9)
       have q400 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q399 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)
       have q401 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q400 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q65 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q9 q4)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q61 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q9 q4)))
       have q402 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q401
       have q403 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q402 hw
       have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q11)
       have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q411
       have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q387 _ q412
       have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q382 _ q413
       have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q371 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q44 q41 q43 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q43
         (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q43)))
       have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q415
       let q417 := q23 + q290
       have q418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q387 + q417) _ q416
       have q419 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q414 q418
       have q422 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q61
       have q427 := fun (q420 : 0 < q65) => have q425 := (fun (q421 : q61 ≤ 0) => have q423 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q422 q421 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q423 q420 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q425 :)
       have q432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q386 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q228 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q87 q34 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32)))
       have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q417 _ q432
       let q434 := q45 + q371
       let q435 := q434 + q381
       have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q433
       have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q386 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q103 q228 q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q34 _ q87 q33
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q33)))
       have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q417 _ q437
       have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q438
       have q440 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q436 q439
       have q441 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q22 _ q12 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q18 _ q21 q17
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17)))
       let q442 := q228 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q32 + q34)
       have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q386 + q442) _ q441
       have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q443
       have q445 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q14) q242
       have q453 := fun (q446 : 0 < q61) (q447 : 0 ≤ q9) => have q451 := (fun (q448 : q4 ≤ 0) => have q449 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q448 q447 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q449 q446 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q451 :)
       have q459 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q234
       have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q442 _ q459
       let q461 := q12 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q17 + q21) + q290
       have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q461 _ q460
       have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q462
       have q464 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q434 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q380 _ q330 q72 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q278 _ q379 q72
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q73 _ q72 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q72))))
       let q465 := q31 + q442
       let q466 := q465 + q461
       have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q466 _ q464
       have q468 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q241 q272
       have q469 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q463 q467 q468
       have q472 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q54 _ q48 q52 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q53 _ q51 q52
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q52)))
       let q473 := q73 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q74
       have q474 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q330 + (q379 + q473)) _ q472
       have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q466 _ q474
       have q476 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q69) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q66)
       have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q473 _ q476
       have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q330 _ q477
       have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ q478
       have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q466 _ q479
       have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q62 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q60))
       have q484 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q70 + q473) _ q483
       have q485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ q484
       let q486 := q465 + q417
       have q487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q486 _ q485
       have q489 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q76 _ q64 q74 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q75 q473 q70 q74
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q73 q74 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q74))))
       have q490 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q486 _ q489
       have q491 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q195 q24 q27 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))
       have q492 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q491
       have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q465 _ q492
       have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q493
       have q502 := fun (q495 : 0 < q71) (q496 : 0 ≤ q68) => have q500 := (fun (q497 : q2 ≤ 0) => have q498 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q496 q497 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q498 q495 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q500 :)
       have q503 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q502 q273 (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q10 1)
       have q508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
       have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q508
       have q510 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
       have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _ q510
       have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q511
       have q513 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q509 q512
       let q515 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2
       let q516 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q515
       let q517 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q518 := q516 + q517
       have q519 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q518 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q515 + q517) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
       have q520 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q518 (q516 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q517 _ q516 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
       have q523 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q518 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q515 + q517) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q516 _ q517 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q515 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
       have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
       have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q515) _ q525
       have q527 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
       have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q527
       have q534 := fun (q504 : q3 = q3) (q505 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q506 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
         have q514 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q513 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)))
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q504) :); have q521 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q519 q520 q505 :); have q522 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q514 q521 :);
         have q524 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q520 q523 q506 :); have q532 := (fun (q507 : q3 < q2) => have q529 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q526 q528 q507 :);
         have q530 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q524 q529 :); have q531 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q522 q530 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q531 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q532 :)
       have q535 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q534 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q536 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q503 q535
       have q537 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q490 q494 q536
       have q543 := fun (q7 : (¬(q8 / (q9 * q10)) ^ 2 / (8 * q3) ≤ q4 ^ 2 / (2 * ‖vec X e y‖ ^ 2) :)) => have q323 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q322 q7 :);
         have q324 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q323 :); have q325 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q298 q324 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q325 :);
         have q327 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q326 :); have q328 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q294 q327 :); have q360 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q355 q325 q359 :);
         have q366 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q347 q360 q365 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q366 :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q367 :);
         have q369 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q333 q339 q368 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q397 q366 q364 :);
         have q404 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q398 q403 :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q404 :); have q406 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q405 :);
         have q407 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q374 q389 q406 :); have q408 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q369 q407 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q328 q408 :);
         have q410 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q277 q409 :); have q428 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q427 q404 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q428 :);
         have q430 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q429 :); have q431 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q388 q419 q430 :); have q454 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q453 q428 q362 :);
         have q455 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q454 :); have q456 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q445 q455 :); have q457 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q456 :);
         have q458 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q440 q444 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q457) :); have q470 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q458 q469 :);
         have q471 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q431 q470 :); have q481 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q398 q403 :);
         have q482 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q475 q480 q481 :); have q488 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q466 _ q17
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q417 q461 q465 q17 q441)) q487 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ q59 q456 q324) :); have q538 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q488 q537 :);
         have q539 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q482 q538 :); have q540 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q471 q539 :); have q541 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q410 q540 :);
         have q542 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q221 q541 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q542 :)
       exact Eq.mpr (id q6) (Classical.byContradiction q543))
    _ ≤ _ := by
      rw [resid_sq]
      have hp := pos X e y
      field_simp
      linarith [sq_nonneg (‖vec X e y‖ - (w).v (peak X e x y))]

end SAV.MX.Loc
